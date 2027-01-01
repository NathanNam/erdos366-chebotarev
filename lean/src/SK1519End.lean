import SK1519Stamp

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


open Erdos366.RegisterGate Erdos366.CommonCuts
open Erdos366.UniformStep (width)
open Erdos366.ShadowGate (marker)
set_option maxHeartbeats 900000
set_option maxRecDepth 13000
variable {β : Type} {k : ℕ} {C : ℝ}

omit [IsGalois ℚ E] in
theorem uniform1519 [Fintype β] (P : Pair β E → Fin (k+1) → List (Entry β E))
    (hc : 0 ≤ C) (ok : ∀ i s, Pattern left width C (P i s)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : ℕ) (i : Pair β E),
      (∀ s, ∀ r ∈ patterns1519 G P i s, δ ≤ width r) ∧
      ∀ (D : ℕ → ℝ) (e m : ℕ), 0 < e → C+1 < D 0 →
        (∀ j < m, 1 ≤ step D e j) → ∀ n ≤ m,
          ∀ b ∈ pool left width (patterns1519 G P i) D e n, δ ≤ span b := by
  choose ρ hρ hp using fun i => full_pool hc (ok i)
  let A : Finset ℝ := Finset.univ.biUnion fun z : Pair β E × Fin (k+1) =>
    ((P z.1 z.2).map width).toFinset
  let T : Finset ℝ := insert 1 (A ∪ Finset.univ.image ρ)
  have hn : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have pos : ∀ a ∈ T, 0 < a := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact zero_lt_one
    rcases Finset.mem_union.mp ha with hmem | hpool
    · obtain ⟨⟨i,s⟩,_,hs⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨r,hrequest,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
      exact ((ok i s).2 r hrequest).2.1
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hpool
      exact hρ i
  refine ⟨T.min' hn, pos _ (T.min'_mem hn), ?_⟩
  intro G i
  constructor
  · intro s r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    change T.min' hn ≤ width q
    apply Finset.min'_le
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_left
    refine Finset.mem_biUnion.mpr ⟨(i,s), Finset.mem_univ _, ?_⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩)
  intro D e m he hi inc n hn' b hb
  rw [pool1519] at hb
  have hmin : T.min' hn ≤ ρ i :=
    Finset.min'_le T _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
  exact hmin.trans (((hp i D e m he hi inc n hn').2.2.2.2.1 b hb).1)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.uniform1519
