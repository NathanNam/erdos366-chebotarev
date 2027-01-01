import SK1516Bands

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


omit [IsGalois ℚ E] in
theorem family1516 :
    ∃ current : ↥d.positiveMass → Labels E L,
      (∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) ∧
      (∀ i (l : L) (g : Gal(E/ℚ)) (I : Band), (l,g,I) ∈ current i →
        d.mesh.z 0 ≤ I.lo ∧ I.hi ≤ d.mesh.z d.mesh.N) ∧
      (∀ i (l : L) (g : Gal(E/ℚ)) (I J : Band), (l,g,I) ∈ current i → (l,g,J) ∈ current i →
        I ≠ J → I.hi < J.lo ∨ J.hi < I.lo) ∧
      ∀ (i : ↥d.positiveMass) (l : L) (g : Gal(E/ℚ)) (u : ℝ), 0 < u →
        (d.marked i.val l g u ↔ ∃ I : Band, (l,g,I) ∈ current i ∧ u ∈ I) := by
  choose current cover bounds gap using bands1516 d
  refine ⟨current, ?_, bounds, gap, cover⟩
  intro m p hp
  unfold currentBands
  rw [hp]
  exact fun i l g => ⟨cover i l g, gap i l g⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.family1516
