import SK186RankAvoid

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.Skeleton.Depths Erdos366.BatchGate Erdos366.RingGate
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8400

variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open Finset Module
open scoped Pointwise

/-- If a subspace has at most k+1 missing dimensions, adjoining a
vector outside it reduces that bound to k. At a full place no condition
is required of the new vector. -/
theorem advance186 {K : Type} [Field K] (W : Submodule K (Fin N → K))
    (x : Fin N → K) (k : ℕ) (h : N ≤ finrank K W + (k+1))
    (hx : W ≠ ⊤ → x ∉ W) :
    N ≤ finrank K (W ⊔ K ∙ x : Submodule K (Fin N → K)) + k := by
  by_cases he : W = ⊤
  · rw [he,top_sup_eq,finrank_top,finrank_pi,Fintype.card_fin]
    exact Nat.le_add_right _ _
  rw [Submodule.finrank_sup_span_singleton (hx he)]
  omega

theorem filled186 {K : Type} [Field K] (W : Submodule K (Fin N → K))
    (h : N ≤ finrank K W) : W = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (by simpa using h)

variable (s : Finset (FinPlace E)) (L : ℕ)
  (W : ∀ v : FinPlace E, Submodule (rf186 v) (Fin N → rf186 v))

/-- Fill the deficits with the same k bounded integer columns at all
places. The conclusion is given for every receiving subspace, so the
columns can then be inserted into a larger matrix without transport
of coefficient vectors. -/
theorem fill186 (hs : s.card ≤ L) (hp : ∀ v ∈ s, L < v.resPrime.val)
    (k : ℕ) (hr : ∀ v ∈ s, N ≤ finrank (rf186 v) (W v) + k) :
    ∃ u : Fin k → Fin N → ℕ, (∀ j i, u j i ≤ s.card * L) ∧
      ∀ v ∈ s, ∀ V : Submodule (rf186 v) (Fin N → rf186 v),
        W v ≤ V → (∀ j, grid186 v (u j) ∈ V) → V = ⊤ := by
  induction k generalizing W with
  | zero =>
    refine ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun v hv V hw _ => ?_⟩
    exact filled186 V ((hr v hv).trans (Submodule.finrank_mono hw))
  | succ k ih =>
    obtain ⟨x,hx,hout⟩ := avoid186 W s L hs hp
    let W' (v : FinPlace E) := W v ⊔ (rf186 v) ∙ grid186 v x
    have hW (v : FinPlace E) (hv : v ∈ s) :
        N ≤ finrank (rf186 v) (W' v) + k :=
      advance186 (W v) _ k (hr v hv) (hout v hv)
    obtain ⟨y,hy,hy'⟩ := ih W' hW
    refine ⟨Fin.cons x y, ?_, fun v hv V hw hc => ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa using hx
      | succ j => simpa using hy j
    · refine hy' v hv V (sup_le hw ?_) (fun j => ?_)
      · apply Submodule.span_le.mpr
        exact Set.singleton_subset_iff.mpr (by simpa using hc 0)
      · simpa using hc j.succ

/-- If the omitted columns consist of an X-indexed family and restoring
them suffices to span, the remaining deficit is at most the size of X. -/
theorem deficit186 {K : Type} [Field K] (W : Submodule K (Fin N → K))
    (x : A → Fin N → K)
    (h : W ⊔ Submodule.span K (Set.range x) = ⊤) :
    N ≤ finrank K W + Fintype.card A := by
  have hu : finrank K (Submodule.span K (Set.range x)) ≤ Fintype.card A := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_card]
    exact Fintype.card_range_le x
  have hle := Submodule.finrank_add_le_finrank_add_finrank W (Submodule.span K (Set.range x))
  rw [h,finrank_top,finrank_pi,Fintype.card_fin] at hle
  exact hle.trans (Nat.add_le_add_left hu _)

variable (v : FinPlace E)

/-- Column span computed after reduction. -/
def colSpace186 (M : Matrix (Fin N) A (𝓞 E)) : Submodule (rf186 v) (Fin N → rf186 v) :=
  Submodule.span (rf186 v) (Set.range fun j i => residueMap v (M i j))

omit [Fintype A] in
theorem colMem186 (M : Matrix (Fin N) A (𝓞 E)) (j : A) :
    (fun i => residueMap v (M i j)) ∈ colSpace186 v M :=
  Submodule.subset_span ⟨j,rfl⟩

theorem fullOfSpan186 (M : Matrix (Fin N) A (𝓞 E)) (h : colSpace186 v M = ⊤) :
    fullAt v M := by
  let R := M.map (residueMap v)
  change LinearIndependent (rf186 v) R.row
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card (Fin N) = finrank (rf186 v) (Submodule.span (rf186 v) (Set.range R.row))
  rw [← R.rank_eq_finrank_span_row,
    R.rank_eq_finrank_span_cols]
  change Fintype.card (Fin N) = finrank (rf186 v) (colSpace186 v M)
  rw [h, finrank_top, finrank_pi]

omit [Fintype A] [Fintype B] in
theorem containsLeft186 (M : Matrix (Fin N) A (𝓞 E)) (U : Matrix (Fin N) B (𝓞 E)) :
    colSpace186 v M ≤ colSpace186 v (appendCols M U) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact colMem186 v (appendCols M U) (.inl j)

omit [Fintype A] [Fintype B] in
theorem containsRight186 (M : Matrix (Fin N) A (𝓞 E)) (U : Matrix (Fin N) B (𝓞 E))
    (j : B) (x : Fin N → ℕ) (hx : ∀ i, U i j = (x i : 𝓞 E)) :
    grid186 v x ∈ colSpace186 v (appendCols M U) := by
  have he : grid186 v x = fun i => residueMap v (appendCols M U i (.inr j)) := by
    funext i
    change (x i : rf186 v) = residueMap v (U i j)
    rw [hx,map_natCast]
  rw [he]
  exact colMem186 v (appendCols M U) (.inr j)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.advance186
#print axioms Erdos366.Skeleton.Neutral.filled186
#print axioms Erdos366.Skeleton.Neutral.fill186
#print axioms Erdos366.Skeleton.Neutral.deficit186
#print axioms Erdos366.Skeleton.Neutral.colSpace186
#print axioms Erdos366.Skeleton.Neutral.colMem186
#print axioms Erdos366.Skeleton.Neutral.fullOfSpan186
#print axioms Erdos366.Skeleton.Neutral.containsLeft186
#print axioms Erdos366.Skeleton.Neutral.containsRight186
