import ChangeImage
import PivotLift
/-! Nonzero Teichmüller elements of every nonnegative rational valuation. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} (F : Fontaine p)

theorem rationalT (q : ℚ) (hq : 0 ≤ q) :
    ∃ a ∈ F.T, a ≠ 0 ∧ ord p (F.θ a) = (q : ℝ) := by
  obtain ⟨a,ha,h⟩ := shift_exists F (2*q) (by positivity)
  have he : F.atShift 0 a = F.θ a := by rw [F.atShift_T _ ha,pow_zero,pow_one]
  have hv := h 0
  rw [he,pow_zero,one_mul,Rat.cast_mul,Rat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hv
  exact ⟨a,ha,fun e => hv.ne (by rw [e,map_zero]),hv.log_eq⟩

theorem denseT {x y : ℝ} (hx : 0 ≤ x) (hy : x < y) :
    ∃ a ∈ F.T, a ≠ 0 ∧ x < ord p (F.θ a) ∧ ord p (F.θ a) < y := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hy
  obtain ⟨a,ha,haz,he⟩ := rationalT F q (by exact_mod_cast hx.trans hq.le)
  exact ⟨a,ha,haz,by rw [he]; exact hq,by rw [he]; exact hq'⟩
end
end Global366.Jet

#print axioms Global366.Jet.rationalT
#check Global366.Jet.denseT
#print axioms Global366.Jet.denseT
