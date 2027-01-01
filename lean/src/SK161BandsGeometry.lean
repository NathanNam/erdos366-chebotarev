import SK161BandsCover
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

/-- Geometry supplies a fixed current family and only linearly many distinct
old bands. Repetitions at different packet indices have already disappeared. -/
theorem old_log_cover (q : ∀ G : ℕ, Plan d G) (hg : geometry d q) :
    ∃ (C : ℝ) (B : Finset Band), 0 < C ∧ ∀ᶠ G : ℕ in atTop,
      (∀ I ∈ B, Calibration.logSize I ≤ G) ∧
      ∃ A : Finset Band, (A.card:ℝ) ≤ C * G ∧ (∀ J ∈ A, Calibration.logSize J ≤ G) ∧
        large d (q G) ⊆ A.biUnion fun J => B.biUnion fun I => meets (q G).κ₀ I J := by
  obtain ⟨C,k,hC,he⟩ := hg.1
  obtain ⟨N,hN⟩ := he.exists
  let B : Finset Band := (univ.biUnion (q N).current).image (fun z => z.2.2)
  refine ⟨C,B,hC,?_⟩
  have hB : ∀ᶠ G : ℕ in atTop, ∀ I ∈ B, Calibration.logSize I ≤ G :=
    (eventually_all_finset _).mpr fun I _ =>
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [he,old_polylog hC k,hB] with G hG hp hb
  let A : Finset Band := (univ.biUnion (q G).old).image (fun z => z.2.2)
  refine ⟨hb,A,le_trans (Nat.cast_le.mpr card_image_le) hG.2.1.1,?_,?_⟩
  · intro J hJ
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hJ
    obtain ⟨a,_,hz⟩ := mem_biUnion.mp hz
    exact (hG.2.1.2 a z hz).2.2.trans hp
  · intro p h
    obtain ⟨a,_,h⟩ := mem_biUnion.mp h
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp h
    obtain ⟨i,_,h⟩ := mem_biUnion.mp h
    obtain ⟨w,hw,h⟩ := mem_biUnion.mp h
    have hj : z.2.2 ∈ A := mem_image.mpr
      ⟨z,mem_biUnion.mpr ⟨a,mem_univ _,hz⟩,rfl⟩
    rw [current_unique d (q G) (q N) hG.1 hN.1 i] at hw
    have hi : w.2.2 ∈ B := mem_image.mpr
      ⟨w,mem_biUnion.mpr ⟨i,mem_univ _,hw⟩,rfl⟩
    refine mem_biUnion.mpr ⟨_,hj,mem_biUnion.mpr ⟨_,hi,?_⟩⟩
    split at h
    · exact h
    · simp at h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_log_cover
