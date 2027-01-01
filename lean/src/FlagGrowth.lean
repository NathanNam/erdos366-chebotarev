import FlagOperator
import SourceLimit

/-! Degree growth of the metric term. With quadratic mass growth, a
polynomial bound on the weighted Hilbert--Schmidt norm suffices to
make its log charge arbitrarily small relative to the cubic scale.
No uniform bound for a particular packet construction is asserted. -/
namespace Global366.SlotEnergy.Component
open GainLink GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

def growthCut (A C : ℝ) (m : ℕ) (δ : ℝ) :=
  (A * (Real.log C + 2*m) / δ)^2

theorem growth_threshold (A C : ℝ) (m : ℕ) (δ : ℝ) :
    ∃ b : ℕ, ∀ n : ℕ, b ≤ n → 1 ≤ (n:ℝ) ∧ growthCut A C m δ ≤ (n:ℝ) := by
  obtain ⟨t,ht⟩ := exists_nat_gt (growthCut A C m δ)
  refine ⟨t+1,fun n hn => ⟨?_,?_⟩⟩
  · exact_mod_cast (show 1 ≤ n by omega)
  · exact ht.le.trans (by exact_mod_cast (show t ≤ n by omega))

theorem log_growth {A C δ x Λ R e : ℝ} {m : ℕ}
    (ha : 0 ≤ A) (hc : 1 ≤ C) (hd : 0 < δ) (he : 0 ≤ e) (hx : 1 ≤ x)
    (hn : growthCut A C m δ ≤ x)
    (hl : 1 ≤ Λ) (hΛ : Λ ≤ C * x^m) (hr : R ≤ A * e * x^2) :
    Real.log Λ * R ≤ δ * (e * x^3) := by
  have xp : 0 < x := zero_lt_one.trans_le hx
  have cp : 0 < C := zero_lt_one.trans_le hc
  have hs : 1 ≤ Real.sqrt x := (Real.le_sqrt zero_le_one xp.le).mpr (by simpa)
  have hlog : Real.log x ≤ 2 * Real.sqrt x := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr xp)
    rw [Real.log_sqrt xp.le] at h
    linarith
  have hb : Real.log Λ ≤ (Real.log C + 2*m) * Real.sqrt x := by
    refine (Real.log_le_log (zero_lt_one.trans_le hl) hΛ).trans ?_
    rw [Real.log_mul cp.ne' (pow_pos xp _).ne',Real.log_pow,add_mul]
    apply add_le_add
    · exact le_mul_of_one_le_right (Real.log_nonneg hc) hs
    · rw [mul_comm (2:ℝ) (m:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
  have hg : A * (Real.log C + 2*m) ≤ Real.sqrt x * δ :=
    (div_le_iff₀ hd).mp (Real.le_sqrt_of_sq_le hn)
  calc
    _ ≤ Real.log Λ * (A * e * x^2) := mul_le_mul_of_nonneg_left hr (Real.log_nonneg hl)
    _ ≤ ((Real.log C + 2*m) * Real.sqrt x) * (A * e * x^2) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = A * (Real.log C + 2*m) * (Real.sqrt x * e * x^2) := by ring
    _ ≤ Real.sqrt x * δ * (Real.sqrt x * e * x^2) :=
      mul_le_mul_of_nonneg_right hg (by positivity)
    _ = δ * (e * (Real.sqrt x)^2 * x^2) := by ring
    _ = _ := by rw [Real.sq_sqrt xp.le]; ring

variable {K P S L : Type} [Field K] [NumberField K] [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}

theorem boundHS_le (r : RowSystem K P S n q f) {b : ℝ} (hb : 1 ≤ b)
    (h : ∀ τ, squareHS r τ ≤ b^2) : boundHS r ≤ b := by
  apply max_le hb
  apply (Real.sqrt_le_left (zero_le_one.trans hb)).mpr
  exact sup'_le _ _ fun τ _ => h τ

variable [IsGalois ℚ K] {x y : K} (d : Presentation x y P S L n)

/-- Only the recorded norm bound is changed. -/
def useHS : Presentation x y P S L n :=
  { d with Λ := boundHS d.rows, bound := operator_bound d.rows }

theorem HS_charge {A C δ : ℝ} {m : ℕ}
    (ha : 0 ≤ A) (hc : 1 ≤ C) (hd : 0 < δ) (hx : 1 ≤ (n:ℝ))
    (hn : growthCut A C m δ ≤ (n:ℝ))
    (h : ∀ τ, squareHS d.rows τ ≤ (C * (n:ℝ)^m)^2)
    (hr : (∑ j, R (packet d.data j)) ≤ A * Module.finrank ℚ K * (n:ℝ)^2) :
    Real.log (useHS d).Λ * (∑ j, R (packet d.data j)) ≤ δ * cubic K n := by
  have hb : 1 ≤ C * (n:ℝ)^m := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hx)
  exact log_growth ha hc hd (Nat.cast_nonneg _) hx hn (useHS d).bound.1
    (boundHS_le d.rows hb h) hr

theorem HS_metric {A C δ : ℝ} {m : ℕ}
    (ha : 0 ≤ A) (hc : 1 ≤ C) (hd : 0 < δ) (hx : 1 ≤ (n:ℝ))
    (hn : growthCut A C m δ ≤ (n:ℝ))
    (h : ∀ τ, squareHS d.rows τ ≤ (C * (n:ℝ)^m)^2)
    (hr : (∑ j, R (packet d.data j)) ≤ A * Module.finrank ℚ K * (n:ℝ)^2) (vol : ℝ) :
    metricError (useHS d).data vol ≤ d.rows.logdet - vol + δ * cubic K n := by
  change d.rows.logdet + Real.log (useHS d).Λ * (∑ j, R (packet d.data j)) - vol ≤ _
  linarith only [HS_charge d ha hc hd hx hn h hr]

/-- An alternative to uniform operator control for the three simultaneous
bounds. Half of the first approximation slack pays for the norm term.
All charges concern a single presentation and survive the change of cap. -/
theorem rowBounds_of_growth {A C δ B T C₀ : ℝ} {m j M k : ℕ}
    (ha : 0 ≤ A) (hc : 1 ≤ C) (hd : 0 < δ) (hx : 1 ≤ (n:ℝ))
    (hn : growthCut A C m (δ/2) ≤ (n:ℝ))
    (h : ∀ τ, squareHS d.rows τ ≤ (C * (n:ℝ)^m)^2)
    (hr : (∑ t, R (packet d.data t)) ≤ A * Module.finrank ℚ K * (n:ℝ)^2)
    (hreg : d.Regular)
    (h₁ : dispersion d.data (Module.finrank ℚ K) (fieldDisc K) +
      (d.rows.logdet - metricInfinity x y n (fun _ _ _ => 0)) ≤
      (T/n + δ/2) * cubic K n)
    (h₂ : residue d.data (Module.finrank ℚ K) (fieldDisc K) ≤
      (B*j*k*(1+1/(n:ℝ))*(1/(n:ℝ)+1/(k:ℝ))^2 + δ) * cubic K n)
    (h₃ : archError d.data (target K n) ≤
      (C₀*((j:ℝ)/M*(1+1/(n:ℝ))+(1/(n:ℝ)+1/(2*(j:ℝ)))^2) + δ) * cubic K n) :
    RowBounds x y C₀ B T j M k n δ := by
  refine ⟨P,S,L,inferInstance,inferInstance,inferInstance,useHS d,hreg,?_,h₂,h₃⟩
  change dispersion d.data (Module.finrank ℚ K) (fieldDisc K) +
    metricError (useHS d).data (metricInfinity x y n (fun _ _ _ => 0)) ≤ _
  have hu := HS_metric d ha hc (half_pos hd) hx hn h hr
    (metricInfinity x y n (fun _ _ _ => 0))
  linarith only [hu,h₁]

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.growth_threshold
#print axioms Global366.SlotEnergy.Component.log_growth
#print axioms Global366.SlotEnergy.Component.boundHS_le
#print axioms Global366.SlotEnergy.Component.HS_charge
#print axioms Global366.SlotEnergy.Component.HS_metric
#print axioms Global366.SlotEnergy.Component.rowBounds_of_growth
