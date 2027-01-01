import SK185Safe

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

/-- The totalized quotient includes vanishing numerator or denominator.
For nonzero inputs every conjugate has absolute value one at v. -/
theorem safeDiv185 {p : ℕ} {x y : E} (hx : safe p x) (hy : safe p y) :
    safe p (x / y) := by
  rcases hx with h | hx
  · exact Or.inl (by rw [h,zero_div])
  rcases hy with h | hy
  · exact Or.inl (by rw [h,div_zero])
  refine Or.inr fun v g => ?_
  rw [map_div₀,map_div₀,hx v g,hy v g,one_div,inv_one]

/- The instance in Arith/Place/Padic already provides the place. -/
example {p : ℕ} (hp : p.Prime) : Nonempty (PPlace E p) := by
  let : Fact p.Prime := ⟨hp⟩
  infer_instance

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.safeDiv185
