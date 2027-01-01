import CorrWitness

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M : ℕ} {D : Mesh} {i j : ℕ}

variable {X Y : Profile ℕ} {a b : ℕ} {u r R δ : ℝ}

def base (X Y : Profile ℕ) (a b : ℕ) (u r : ℝ) :=
  (X a (1/r):ℝ) * (Y b (u/r):ℝ)

theorem one_diff (hx : SmallAt X a) (hy : SmallAt Y b) (hu : 0 < u) (hr : 0 < r) :
    ‖base X Y a b u r - base X Y a b 1 r‖ ≤ 1 := by
  have h (v : ℝ) (hv : 0 < v) : 0 ≤ base X Y a b v r ∧ base X Y a b v r ≤ 1 := by
    have he := product_cap hx hy hv hr
    unfold unitCap at he
    unfold base
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)] at he
    refine ⟨by positivity,he.trans ?_⟩
    simp only [Set.indicator]
    split <;> norm_num
  rw [Real.norm_eq_abs,abs_le]
  have h1 := h _ hu
  have h2 := h _ zero_lt_one
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

theorem large_diff (W : ℝ → ℝ) (hm : Monotone W) (hx : SmallAt X a)
    (hd : ∀ x y : ℝ, 0 < x → x ≤ y → |(Y b y : ℝ) - (Y b x : ℝ)| ≤ W y - W x)
    (hu : 0 < u) (h1 : u ≤ 1) (hr : 0 < r) :
    ‖base (trim R X) (trim R Y) a b u r - base (trim R X) (trim R Y) a b 1 r‖ ≤
      W (1/r) - W (u/r) := by
  have h := div_le_div_of_nonneg_right h1 hr.le
  unfold base
  by_cases hR : 1/r < R
  · simp only [trim,ite_eq_left hR,ite_eq_left (h.trans_lt hR)]
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_sub_comm,abs_of_nonneg (by positivity :
      0 ≤ (X a (1/r):ℝ))]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hd _ _ (div_pos hu hr) h)
    exact_mod_cast hx.1 _ (one_div_pos.mpr hr)
  · simp only [trim,ite_eq_right hR,Nat.cast_zero,zero_mul,sub_self,norm_zero]
    exact sub_nonneg.mpr (hm h)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms one_diff
#print axioms large_diff
