import SK209Q
import SK241Quad

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset
open scoped BigOperators
local notation "size[" n "]" => 2*((n:ℕ)+1)
variable {ω : ℂ} {n : ℕ}
set_option maxHeartbeats 7800000

theorem denom293 {r : ℂ} (hr : ‖r‖ < 1) (n : ℕ) : 1 - r^(n+1) ≠ 0 := by
  have h := pow_lt_one₀ (norm_nonneg _) hr (Nat.succ_ne_zero n)
  rw [← norm_pow] at h
  intro he
  rw [← sub_eq_zero.mp he,norm_one] at h
  exact lt_irrefl _ h

/-- Clear the denominator on the even cycle before summing. -/
theorem expand293 (A B r z : ℂ) (hz : z^size[n] = 1) (hr : ‖r‖ < 1) :
    ((z*A + z^2*B)/(1-r*z^2)) * (1-r^(n+1)) =
    ∑ i ∈ range (n+1), ((z^(2*i+1))*(r^i*A) + (z^(2*i+2))*(r^i*B)) := by
  have hp : (r*z^2)^(n+1) = r^(n+1) := by rw [mul_pow,← pow_mul,hz,mul_one]
  have hd : 1 - r*z^2 ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he,one_pow] at hp
    exact denom293 hr n (sub_eq_zero.mpr hp)
  have hg : 1-r^(n+1) = (1-r*z^2) * ∑ i ∈ range (n+1), (r*z^2)^i := by
    rw [← hp]
    linear_combination (mul_geom_sum (r*z^2) (n+1))
  rw [hg,← mul_assoc,div_mul_cancel₀ _ hd,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow,pow_add,pow_add,← pow_mul]
  ring

theorem block293 (hw : IsPrimitiveRoot ω size[n]) (A B r : ℂ) (i : ℕ) (hi : i ≤ n) :
    (∑ j ∈ range size[n],
      ((ω^j)^(2*i+1)*(r^i*A) + (ω^j)^(2*i+2)*(r^i*B))) =
      if i = n then (size[n]:ℂ) * (r^n*B) else 0 := by
  rw [sum_add_distrib,← sum_mul,← sum_mul,
    mode209 hw (k:=2*i+1) (by omega) (by omega),zero_mul,zero_add]
  by_cases h : i = n
  · subst i
    have he (j : ℕ) : (ω^j)^(2*n+2) = 1 := by
      rw [show 2*n+2 = size[n] by omega,pow_right_comm,hw.pow_eq_one,one_pow]
    simp [he]
  · simp [h,mode209 hw (k:=2*i+2) (by omega) (by omega)]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.denom293
#print axioms Erdos366.Skeleton.Neutral.expand293
#print axioms Erdos366.Skeleton.Neutral.block293
