import SK160MeshR
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

variable (p : Plan d G)

/-- Mean current charge after dividing out the actual batch and sector mass. -/
def currentBill (i : ↥d.positiveMass) (l : L) : ℝ :=
  (∑ a, currentCharge d p a i l / ((batch G : ℝ) * p.out.mass)) / p.A

def targetBill (i : ↥d.positiveMass) (l : L) : ℝ :=
  let f := SlotEnergy.indicator d.marked i.val l
  widthMean d p * R f + d.mesh.value f / share d l + d.mesh.C f / share d l +
    R f * ellMean d p l / ((Module.finrank ℚ E : ℝ) * share d l)

/-- Separate the old charge and interchange the finite sums. The
normalization is an identity before any limiting estimate. -/
theorem archFee_split :
    archFee d p =
      (∑ a, ∑ c : Current d, ∑ b, ∑ z ∈ p.old a, oldCharge d p a c b z) /
        normalizer (first d p) +
      ∑ i, ∑ l, currentBill d p i l := by
  rw [archFee, add_div]
  congr 1
  have hn : normalizer (first d p) = ((batch G : ℝ) * p.out.mass) * p.A := by
    change (p.A : ℝ) * batch G * p.out.mass = _
    rw [mul_assoc,mul_comm (p.A : ℝ)]
  rw [hn,div_mul_eq_div_div]
  simp only [currentBill, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- The width term counts every unit of leaf mass once. -/
theorem targetBill_sum :
    (∑ i, ∑ l, targetBill d p i l) =
      widthMean d p * rTotal d + leafEnergy d + leafTotal d + oldTotal d p := by
  simp only [targetBill, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum, sum_leaves_R]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.currentBill
#print axioms Erdos366.Skeleton.Neutral.targetBill
#print axioms Erdos366.Skeleton.Neutral.archFee_split
#print axioms Erdos366.Skeleton.Neutral.targetBill_sum
