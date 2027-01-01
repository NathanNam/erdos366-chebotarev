import SK160Mesh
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

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

private theorem leafSq (j : P) (l : L) (g : Gal(E/ℚ)) (u : ℝ) :
    (SlotEnergy.indicator d.marked j l g u : ℝ)^2 =
      (SlotEnergy.indicator d.marked j l g u : ℝ) := by
  by_cases h : d.marked j l g u <;> simp [SlotEnergy.indicator,h]

theorem indicator_square (j : P) (l : L) :
    R2 (SlotEnergy.indicator d.marked j l) = R (SlotEnergy.indicator d.marked j l) := by
  unfold R2 R
  simp_rw [leafSq]

theorem sum_leaves_R (j : P) :
    (∑ l, R (SlotEnergy.indicator d.marked j l)) = R (counts d.marked j) := by
  unfold R
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← integral_finsetSum _ (fun l _ => Mesh.intR (d.leafStep j l) g)]
  simp only [counts,Nat.cast_sum,Finset.sum_div]

/-- The nominal reciprocal length summed over all labelled pieces on
one leaf agrees with its integral, including when the list is empty. -/
theorem nominal_mass (p : Plan d G) (hp : currentBands d p)
    (i : ↥d.positiveMass) (l : L) :
    (∑ z ∈ (p.current i).filter (fun z => z.1 = l),
      (1/z.2.2.lo - 1/z.2.2.hi)) = R (SlotEnergy.indicator d.marked i.val l) := by
  rw [current_by_label, ← indicator_square, R2]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [labelSquare_eq (d.leafStep i.val l) g]
  have he (a b : ℝ) : -(1/b) - -(1/a) = 1/a - 1/b := by ring
  simpa only [gridSquare,gridValues,cellRight,cellLeft,leafSq,he] using
    current_mesh d p hp i l g (fun x => -(1/x))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.indicator_square
#print axioms Erdos366.Skeleton.Neutral.sum_leaves_R
#print axioms Erdos366.Skeleton.Neutral.nominal_mass
