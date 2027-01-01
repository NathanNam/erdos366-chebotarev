import BR78Finish

namespace Erdos366.MomentProof
open Real NumberField Module Erdos366.CellGate Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

def bump (g : ℝ) := exp (-(g^2)/3)

def offset (E : Type) [Field E] [NumberField E] :=
  (log (finrank ℚ E) + logRoot E - log (2*π*exp 1))/2

def ball (E : Type) [Field E] [NumberField E] (b p r : ℕ) (g : ℝ) :=
  exp (log b/2 + starWidth b p r + offset E + bump g)

theorem bump_range (g : ℝ) : 0 < bump g ∧ bump g ≤ 1 := by
  exact ⟨exp_pos _,exp_le_one_iff.mpr (by nlinarith [sq_nonneg g])⟩

theorem ceil_bound (g : ℝ) :
    exp (g^2) ≤ (⌈exp (g^2)⌉₊:ℝ) ∧ log (⌈exp (g^2)⌉₊:ℝ) ≤ g^2+1 := by
  have lo := Nat.le_ceil (exp (g^2))
  refine ⟨lo,(log_le_iff_le_exp ((exp_pos _).trans_le lo)).mpr ?_⟩
  rw [exp_add]
  refine (Nat.ceil_lt_add_one (exp_pos (g^2)).le).le.trans ?_
  have one : 1 ≤ exp (g^2) := one_le_exp (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (g^2)).le]

theorem surplus {g b e p : ℝ} (hg : 100 ≤ g)
    (hb : exp (g^2) ≤ b) (he : 1 ≤ e) (be : log e ≤ g^2)
    (bb : log b ≤ g^2+1) (bp : log p ≤ 2*g^3) :
    log (b*e) + 1 + 4 * log p ≤ b * e * bump g := by
  have lb : 0 < b := (exp_pos _).trans_le hb
  rw [log_mul lb.ne' (by linarith : e ≠ 0)]
  calc
    _ ≤ (g^2/3+1)^2 := by
      have a : g^2 ≤ g^3 := by nlinarith [mul_nonneg (show 0 ≤ g-1 by linarith) (sq_nonneg g)]
      have slack := mul_nonneg (show 0 ≤ g-100 by linarith) (show 0 ≤ g^3 by positivity)
      nlinarith [show (1:ℝ) ≤ g^2 by nlinarith]
    _ ≤ (exp (g^2/3))^2 := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
    _ = exp (g^2) * bump g := by
      unfold bump
      rw [sq (exp _), ← exp_add,← exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb.trans (le_mul_of_one_le_right lb.le he))
      (bump_range _).1.le

theorem bump_negligible (A : ℝ) :
    ∀ᶠ G : ℕ in atTop, 3 * bump (log G) ≤ (G:ℝ)^(-A) := by
  have lim : Tendsto (fun G : ℕ => log G) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),lim.eventually (eventually_ge_atTop (3*(A+1))),
    lim.eventually (eventually_ge_atTop 3)] with G h hA h3
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<G)]
  refine (mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ exp 3 by linarith [add_one_le_exp 3])
    (bump_range _).1.le).trans ?_
  unfold bump
  rw [← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hA (Real.log_natCast_nonneg G)]

variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]

theorem ball_eq {b : ℕ} (hb : 0 < b) (p r : ℕ) (g : ℝ) :
    π * ball E b p r g ^ 2 * exp 1 =
      (halfDim E b : ℝ) * exp (2 * starWidth b p r + logRoot E + 2 * bump g) := by
  have he : 0 < (finrank ℚ E : ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℚ E)
  have eq : (halfDim E b : ℝ) = (b:ℝ) * finrank ℚ E / 2 := by linarith [dim_real E b]
  rw [eq]
  unfold ball
  apply Real.log_injOn_pos
  · exact Set.mem_Ioi.mpr (by positivity)
  · exact Set.mem_Ioi.mpr (by positivity)
  unfold offset
  simp (disch := positivity) only [log_mul, log_div, log_pow, log_exp, Nat.cast_ofNat]
  ring

theorem source_scales {C K : ℝ} {b p : ℕ} (r : ℕ) (g : ℝ) (hC : 0 < C) (hK : 0 < K)
    (hg : 100 ≤ g) (hb : b = ⌈exp (g^2)⌉₊) (hp : 0 < p)
    (he : log (finrank ℚ E) ≤ g^2)
    (hc : log 2 + log (finrank ℚ E) + log C + log (√2) - offset E + 1 ≤ g^2)
    (hk : log K - offset E ≤ g^2) (ho : log 2 + offset E + 2 ≤ g^2/2)
    (lp : log p ≤ 2*g^3) (lo : 2*g^2 ≤ starWidth b p r)
    (hi : (finrank ℚ E : ℝ) * starWidth b p r ≤ log p / 2) :
    Scales E C b p r (ball E b p r g) (bump g) (4 * log p) ∧
      √(b:ℝ) * K ≤ ball E b p r g * bump g := by
  obtain ⟨bl,bu⟩ := ceil_bound g
  rw [← hb] at bl bu
  have bn : 0 < (b:ℝ) := (exp_pos _).trans_le bl
  have en : 1 ≤ (finrank ℚ E : ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℚ E)
  have ep : 0 < (finrank ℚ E : ℝ) := by linarith
  have z := bump_range g
  have pos : 0 < ball E b p r g := exp_pos _
  refine ⟨⟨pos,?_,ball_eq E (by exact_mod_cast bn) p r g,?_,surplus hg bl en he bu lp⟩,?_⟩
  · rw [NumberField.Embeddings.card]
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_mul (by norm_num) pos.ne',ball,log_exp]
    have less : log 2 + (log b / 2 + starWidth b p r + offset E + bump g) <
        2 * starWidth b p r := by linarith [z.2,sq_nonneg g]
    linarith only [hi,mul_lt_mul_of_pos_left less ep]
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_div pos.ne' (by positivity),ball,log_exp,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_sqrt bn.le]
    linarith [z.1]
  · apply (log_le_log_iff (by positivity) (mul_pos pos z.1)).mp
    rw [log_mul (by positivity) hK.ne',log_sqrt bn.le,log_mul pos.ne' z.1.ne',ball,
      log_exp,show log (bump g) = -(g^2)/3 by exact log_exp _]
    linarith [z.1,sq_nonneg g]

end
end Erdos366.MomentProof
