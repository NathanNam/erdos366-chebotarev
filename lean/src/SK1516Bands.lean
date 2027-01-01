import SK1516Runs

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
theorem bands1516 (i : ↥d.positiveMass) :
    ∃ U : Labels E L,
      (∀ (l : L) (g : Gal(E/ℚ)) (u : ℝ), 0 < u →
        (d.marked i.val l g u ↔ ∃ I : Band, (l,g,I) ∈ U ∧ u ∈ I)) ∧
      (∀ (l : L) (g : Gal(E/ℚ)) (I : Band), (l,g,I) ∈ U →
        d.mesh.z 0 ≤ I.lo ∧ I.hi ≤ d.mesh.z d.mesh.N) ∧
      ∀ (l : L) (g : Gal(E/ℚ)) (I J : Band), (l,g,I) ∈ U → (l,g,J) ∈ U →
        I ≠ J → I.hi < J.lo ∨ J.hi < I.lo := by
  choose s cover bounds gap using runs1516 d i
  let U : Labels E L := (Finset.univ : Finset (L × Gal(E/ℚ))).biUnion fun a =>
    (s a.1 a.2).image fun I => (a.1, a.2, I)
  have mem (l : L) (g : Gal(E/ℚ)) (I : Band) : (l,g,I) ∈ U ↔ I ∈ s l g := by
    constructor
    · intro h
      obtain ⟨⟨l', g'⟩, _, hm⟩ := Finset.mem_biUnion.mp h
      obtain ⟨J, hJ, he⟩ := Finset.mem_image.mp hm
      change (l',g',J) = (l,g,I) at he
      cases he
      exact hJ
    · intro h
      exact Finset.mem_biUnion.mpr ⟨(l,g), Finset.mem_univ _, Finset.mem_image.mpr ⟨I,h,rfl⟩⟩
  refine ⟨U, ?_, ?_, ?_⟩
  · intro l g u hu
    simpa only [mem] using cover l g u hu
  · intro l g I hI
    exact bounds l g I ((mem l g I).mp hI)
  · intro l g I J hI hJ
    exact gap l g I ((mem l g I).mp hI) J ((mem l g J).mp hJ)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bands1516
