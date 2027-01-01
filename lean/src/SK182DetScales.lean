import SK178Tile
import AM21Correction

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet
open Global366.RealLocal Erdos366.SourceLists
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8900

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (b : Stage d)

/-- Extend the live-row scale by one on omitted rows. -/
def detScale182 (i : P) : E :=
  if h : i ∈ d.positiveMass then b.a ⟨i,h⟩ else 1

theorem detScaleNe182 (hp : padded d b) (i : P) : detScale182 d b i ≠ 0 := by
  unfold detScale182
  split
  · exact (hp.1 _).1
  · exact one_ne_zero

open Finset

omit [NumberField E] [IsGalois ℚ E] in
theorem detLayerCount182 (r : P → ℕ) (a : P → E) :
    (∏ k ∈ range (univ.sup r), ∏ i : {i : P // k+1 ≤ r i}, a i.val) =
      ∏ i, a i ^ r i := by
  have hk (l : ℕ) :
      (∏ i : {i : P // l ≤ r i}, a i.val) = ∏ i, if l ≤ r i then a i else 1 := by
    rw [← Finset.prod_filter, Finset.prod_subtype _ (p := fun i => l ≤ r i) (by simp)]
  simp_rw [hk]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Flag.levels_count, min_eq_right (Finset.le_sup (f := r) (Finset.mem_univ i))]

/-- The product of level denominators equals the calibration product
with the full multiplicities. There is no extra factor for padded rows. -/
theorem detScaleProd182 (r : P → ℕ) :
    (∏ k ∈ range (univ.sup r), ∏ i : {i : P // k+1 ≤ r i}, detScale182 d b i.val) =
      ∏ i : ↥d.positiveMass, b.a i ^ r i.val := by
  rw [detLayerCount182]
  have he : (∏ i, detScale182 d b i ^ r i) =
      ∏ i ∈ d.positiveMass, detScale182 d b i ^ r i := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    simp [detScale182,hi]
  rw [he,Finset.prod_subtype d.positiveMass (p := fun i => i ∈ d.positiveMass)
    (fun _ => Iff.rfl)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [detScale182,i.property]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.detScale182
#print axioms Erdos366.Skeleton.Neutral.detScaleNe182
#print axioms Erdos366.Skeleton.Neutral.detLayerCount182
#print axioms Erdos366.Skeleton.Neutral.detScaleProd182
