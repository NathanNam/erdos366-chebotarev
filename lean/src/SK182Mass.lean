import SK182Count
import SK182Original
import SK182ListData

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

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.SourceLists Erdos366.Cells Global366.GainLink.Packet Global366.GainLink
open MeasureTheory
variable (b : Stage d) (v : FinPlace E) (e : E →+* ℂ_[v.resPrime])

theorem sourceDensity182 (h : Option S) {u : ℝ} (hu : 0 < u) :
    sumOrders (tag (v := v) e (tileG182 d)) (listData182 d b v e) (rank182 d h).val u =
      ∑ g : Gal(E/ℚ), ((∑ i, ShortRows.orders d h g u i : ℕ) : ℝ) := by
  let G := tag (v := v) e (tileG182 d)
  let f := fun z => listOrder (listData182 d b v e z u) (rank182 d h).val
  have hsub : Finset.univ.image G ⊆ Finset.univ.image (branch182 v e) := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image_of_mem (branch182 v e) (Finset.mem_univ (tileG182 d j))
  change (∑ z ∈ Finset.univ.image G, f z) = _
  rw [Finset.sum_subset hsub,Finset.sum_image (injectBranch182 v e).injOn]
  · refine Finset.sum_congr rfl fun g _ => ?_
    unfold f
    rw [listAt182 d b v e g u hu, countList182]
  · intro z hz ho
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hz
    unfold f
    rw [listAt182 d b v e g u hu, countList182]
    suffices (∑ i, ShortRows.orders d h g u i) = 0 by rw [this,Nat.cast_zero]
    refine Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_not_pos fun hpos => ho ?_
    let a := (d.rows.basis g u hu 1 one_pos).reindex ⟨ShortRows.column n h i,hpos⟩
    let j := (old182 d v e g hu).symm a
    exact Finset.mem_image.mpr ⟨j.val,Finset.mem_univ _,j.property.2.1⟩

theorem sourceMass182 (h : Option S) :
    sourceMass (tag (v := v) e (tileG182 d)) (listData182 d b v e) (rank182 d h).val =
      graphB d h := by
  unfold sourceMass graphB B
  rw [← integral_finsetSum Finset.univ (fun g _ => Mesh.intB (blockProfile182 d h) g)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [sourceDensity182 d b v e h hu, Finset.sum_div]

theorem pivotMass182 (t : Option S → ℝ) :
    (∑ j ∈ Finset.range (Fintype.card (Option S)),
      offset182 d t j * sourceMass (tag (v := v) e (tileG182 d)) (listData182 d b v e) j) =
        pivotPart d t := by
  unfold pivotPart
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  refine Fintype.sum_equiv (rank182 d) _ _ fun h => ?_
  simp only [offsetAt182,sourceMass182]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sourceDensity182
#print axioms Erdos366.Skeleton.Neutral.sourceMass182
#print axioms Erdos366.Skeleton.Neutral.pivotMass182
