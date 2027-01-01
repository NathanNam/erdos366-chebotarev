import SK157End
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

omit [IsGalois ℚ E] in
/-- Only positive-mass rows can occur at a positive level of a positive slot. -/
theorem level_positive (g : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : 0 < k)
    (i : P) (hi : k ≤ counts d.marked i g u) : i ∈ d.positiveMass := by
  apply Finset.mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  by_contra! h
  have he := nullProfile (d.step i)
    (le_antisymm h (Component.Splice.Cross.nonneg_R _)) g u hu
  exact (hk.trans_le hi).ne' he

abbrev Live (g : Gal(E/ℚ)) (u : ℝ) (k : ℕ) :=
  {i : Coord n S // k ≤ finalOrders d.scalar n g u i}

def stageRow (g : Gal(E/ℚ)) (u : ℝ) (k : ℕ) (i : Live d g u k)
    (j : Fin (Fintype.card (Coord n S))) : E :=
  d.rows.finalRows g u i.val (b.yOrd.symm j)

/-- Pass through the unscaled packet span and use the slot basis. -/
theorem stageRow_span (hp : padded d b) (g : Gal(E/ℚ))
    {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : 0 < k) :
    Submodule.span E (Set.range (stageRow d b g u k)) =
      pureLayer d b.rows b.yOrd g u k := by
  let T : (Coord n S → E) →ₗ[E] (Fin (Fintype.card (Coord n S)) → E) :=
    { toFun := fun r j => r (b.yOrd.symm j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let old := fun i : {i // k ≤ counts d.marked i g u} => d.rows.packetRows i.val
  let new := fun i : Live d g u k => d.rows.finalRows g u i.val
  have hh : Submodule.span E (Set.range old) = Submodule.span E (Set.range new) :=
    (d.rows.basis g u hu k hk).span_eq
  have he (i : ↥d.positiveMass) :
      (fun j => (b.rows (.inl i) (b.yOrd.symm j) : E)) = b.a i • T (d.rows.packetRows i.val) :=
    funext fun j => (hp.1 i).2 (b.yOrd.symm j)
  change Submodule.span E (Set.range (T ∘ new)) = _
  rw [Set.range_comp,← Submodule.map_span,← hh,Submodule.map_span,← Set.range_comp]
  unfold pureLayer
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    let a : ↥d.positiveMass := ⟨i,level_positive d g hu hk i hi⟩
    apply (Submodule.smul_mem_iff _ (hp.1 a).1).mp
    exact Submodule.subset_span ⟨a,hi,(he a).symm⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [he i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val,hi⟩,rfl⟩)

omit [IsGalois ℚ E] in
/-- No layer past the number of leaf labels contributes, including in
the symmetric block, where the order is defined by a different formula. -/
theorem levelBound (g : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) (i : Coord n S) :
    finalOrders d.scalar n g u i ≤ Fintype.card L := by
  by_contra! h
  let q := (d.rows.basis g u hu (Fintype.card L + 1) (Nat.succ_pos _)).reindex ⟨i,h⟩
  have hx : Fintype.card L + 1 ≤ counts d.marked q.val g u := q.property
  have hl : counts d.marked q.val g u ≤ Fintype.card L := by
    rw [counts]
    calc
      _ ≤ ∑ _ : L, (1:ℕ) := Finset.sum_le_sum fun l _ => by
        unfold SlotEnergy.indicator
        split <;> simp
      _ = _ := by simp
  omega

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.level_positive
#print axioms Erdos366.Skeleton.Neutral.Live
#print axioms Erdos366.Skeleton.Neutral.stageRow
#print axioms Erdos366.Skeleton.Neutral.stageRow_span
#print axioms Erdos366.Skeleton.Neutral.levelBound
