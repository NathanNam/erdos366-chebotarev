import SK293Geom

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

/-- Exactly one even term survives on the full cycle. -/
theorem cycle293 (hw : IsPrimitiveRoot ω size[n]) (A B r : ℂ) (hr : ‖r‖ < 1) :
    (∑ j ∈ range size[n], ((ω^j*A + (ω^j)^2*B)/(1-r*(ω^j)^2))) =
      (size[n]:ℂ) * (r^n*B / (1-r^(n+1))) := by
  have hω (j : ℕ) : (ω^j)^size[n] = 1 := by rw [pow_right_comm,hw.pow_eq_one,one_pow]
  rw [← mul_div_assoc,eq_div_iff (denom293 hr n),sum_mul]
  simp_rw [fun j => expand293 A B r _ (hω j) hr]
  rw [sum_comm]
  trans ∑ i ∈ range (n+1), if i = n then (size[n]:ℂ) * (r^n*B) else 0
  · exact sum_congr rfl fun i hi => block293 hw A B r i (Nat.le_of_lt_succ (mem_range.mp hi))
  · simp

/-- The exact mean for a rotated circle. The rotation may be an
arbitrary point of the closed unit disk. -/
theorem mean293 (hw : IsPrimitiveRoot ω size[n]) (A B r z : ℂ)
    (hr : ‖r‖ < 1) (hz : ‖z‖ ≤ 1) :
    (∑ j : Fin size[n], ((ω^j.val*z*A + (ω^j.val*z)^2*B)/(1-r*(ω^j.val*z)^2))) /
      (size[n]:ℂ) = (r*z^2)^n*(z^2*B) / (1-(r*z^2)^(n+1)) := by
  have he : ‖r*z^2‖ < 1 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans_lt hr
  rw [Fin.sum_univ_eq_sum_range (fun j => ((ω^j*z*A + (ω^j*z)^2*B)/(1-r*(ω^j*z)^2)))]
  refine (congrArg (· / (size[n]:ℂ)) (Eq.trans ?_ (cycle293 hw (z*A) (z^2*B) (r*z^2) he))).trans ?_
  · exact sum_congr rfl fun j _ => by congr 1 <;> ring
  · have hpos : (2*(n+1) : ℕ) ≠ 0 := by omega
    have hne : (size[n]:ℂ) ≠ 0 := by exact_mod_cast hpos
    exact mul_div_cancel_left₀ _ hne


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cycle293
#print axioms Erdos366.Skeleton.Neutral.mean293
