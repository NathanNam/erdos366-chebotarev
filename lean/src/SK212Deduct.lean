import SK212Mass
import SK212Jets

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
variable (M : Rows d)

theorem pivotSum212 {N : ℕ} (s : Finset (Fin N)) (c : ℝ) :
    (∑ i : Fin N, if i ∈ s then c else 0) = (s.card:ℝ) * c := by
  rw [Finset.sum_ite_mem_eq,Finset.sum_const,nsmul_eq_mul]

omit [IsGalois ℚ E] in
/-- The deduction of all rows equals the total mass of positive marked
letters. This uses the actual pivot definition with the identity for R. -/
theorem deduct212 (hm : Function.Bijective M.mulVec) :
    ∑ j, deduction d M j = (Module.finrank ℚ E : ℝ) * ∑ i : Padded d, scaledMass d i := by
  rw [scaled212]
  simp_rw [fun i : ↥d.positiveMass => logMass_mid (d.step i.val)]
  unfold deduction
  rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset ↥d.positiveMass))]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset ↥d.positiveMass))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  simp_rw [pivotSum212,pivots212 d M hm]
  exact levels212 d g _ _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pivotSum212
#print axioms Erdos366.Skeleton.Neutral.deduct212
