import SK179Max
import SK179Forward
import SK179Rank
import SK179Basis
import SK179Sum
import SK139DepthUse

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

open Finset Module
variable {K : Type} [Field K] {N : ℕ}

/-- Spectral Lemma 7.22 with the exact two lists recorded in SK139Depth.
Use first pivots to choose optimal rows and last pivots to count jumps. -/
theorem matchAll179 : Erdos366.Skeleton.Depths.matchingDepths := by
  intro F _ m V H h ha hh
  choose w v hv using best179 V H h hh
  let u : Fin m → ℝ := fun i => if i ∈ pivots V then H else h i
  have hu : ∀ i, u i ≤ H := by
    intro i
    unfold u
    split
    · exact le_rfl
    · exact (hh i).2.le
  have hw : ∀ i, w i ≤ H := fun i => (hv i).2.2.1
  have he : (∑ i, w i) = ∑ i, u i := by
    apply sumLevels179 H w u hw hu
    intro t ht
    rw [← show pivots (forward V H h t) = univ.filter (fun i => t ≤ u i) from
      forwardPivots179 V H h ha ht, ← pivotCount179]
    congr 1
    exact filter_congr fun i _ => ((hv i).2.2.2.2 t ht).symm
  obtain ⟨B,hB⟩ := startBasis179 v fun i => (hv i).1
  refine ⟨B,w,?_,?_⟩
  · intro i
    obtain ⟨hf,h₀,h₁,h₂,_⟩ := hv i
    rw [hB]
    exact ⟨hf,h₀,h₁,h₂,availableReverse179 H h ha _ i hf,
      by linarith only [h₀],by linarith only [h₁,(hh i).1]⟩
  · rw [← Finset.sum_div,Finset.sum_sub_distrib,he,← Finset.sum_sub_distrib]
    have hs : (∑ i, (u i - h i)) = ∑ j ∈ pivots V, (H - h j) := by
      calc
        _ = ∑ i, if i ∈ pivots V then H - h i else 0 := by
          apply sum_congr rfl
          intro i _
          unfold u
          split <;> simp
        _ = _ := by rw [← sum_filter]; simp
    rw [hs]

theorem rowTen179 : Erdos366.Skeleton.Depths.specializedDepths := by
  intro F _ _ _ _ a c _ m _ _ I J M _ _ _ D _
  unfold depthUses
  intro N' G' A _ _ q _ R _ _
  exact ⟨fun _ _ _ _ _ _ _ => matchAll179 _ _ _,fun _ _ => matchAll179 _ _ _⟩

example : Erdos366.Skeleton.Depths.matchingDepths := matchAll179
example : Erdos366.Skeleton.Depths.specializedDepths := rowTen179

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.matchAll179
#print axioms Erdos366.Skeleton.Neutral.rowTen179
