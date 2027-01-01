import DB12Geometry

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

variable {α σ : Type} [Fintype σ] {lo w : α → ℝ} {P : σ → List α}
  {C : ℝ} {D : ℕ → ℝ} {e k n : ℕ}

theorem pool_fit (ok : ∀ s, Pattern lo w C (P s)) (hi : C+1 < D 0)
    (he : 0 < e) (inc : ∀ i < n, 1 ≤ step D e i) (s : σ) :
    FitsOrder lo w (dest lo w 0 (P s)) (P s) (pool lo w P D e n) 0
      (D n + total w (P s)) :=
  extend (ok s) (by linarith only [hi]) (symbol_fit ok (D 0) s) (layers_spec D he n).2.1
    (fun t ht => zero_lt_one.trans_le (layers_pos he inc t ht))

/-- One subdivision works for every prefix of the later groups.
The lower bound on the width does not depend on D, e or k. -/
theorem full_pool (hc : 0 ≤ C) (ok : ∀ s, Pattern lo w C (P s)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : ℕ → ℝ) (e k : ℕ), 0 < e → C+1 < D 0 →
      (∀ i < k, 1 ≤ step D e i) → ∀ n ≤ k,
      let U := pool lo w P D e n
      (∃ W, pool lo w P D e k = U ++ W) ∧ U.Nodup ∧
      U.length ≤ (∑ s, (P s).length)+1+n*e ∧ total span U = D n ∧
      (∀ b ∈ U, δ ≤ span b ∧ span b ≤ D n) ∧
      ∀ s, let d := dest lo w 0 (P s)
           FitsOrder lo w d (P s) U 0 (D n+total w (P s)) ∧
           ∀ b ∈ U, 0 ≤ d b.1 ∧ d b.1 + span b ≤ D n+total w (P s) := by
  obtain ⟨δ,hδ,first⟩ := shared hc ok
  have hp := lt_min hδ zero_lt_one
  refine ⟨min δ 1,hp,?_⟩
  intro D e k he large inc n hn
  have next := fun i (h : i < n) => inc i (h.trans_le hn)
  have lower : ∀ b ∈ pool lo w P D e n, min δ 1 ≤ span b := by
    intro b hb
    rcases List.mem_append.mp hb with h|h
    · exact le_trans (min_le_left _ _) ((first (D 0) large).2.2.2.1 b h).1
    · exact le_trans (min_le_right _ _) (layers_pos he next b h)
  have pos := fun b (h : b ∈ pool lo w P D e n) => hp.trans_le (lower b h)
  have tiled := pool_exact lo w P D he n
  refine ⟨pool_prefix lo w P D e hn,distinct tiled pos,pool_size lo w P D he n,?_,?_,?_⟩
  · rw [pool,total,List.map_append,List.sum_append]
    have f := (first (D 0) large).2.2.1
    change total span (common lo w P (D 0)) + total span (layers D e n) = _
    rw [f]
    have add : ∀ (U : List Piece) (a : ℝ), Exact Prod.fst span U a (D n) →
        a + total span U = D n := by
      intro U a h
      induction U generalizing a with
      | nil => simpa [total] using (show D n = a from h).symm
      | cons b bs ih =>
        unfold total
        rw [List.map_cons,List.sum_cons,← add_assoc]
        exact ih (a+span b) h.2
    exact add _ _ (layers_spec D he n).2.1
  · intro b hb
    obtain ⟨x,y⟩ := (exact_bounds tiled pos).2 b hb
    exact ⟨lower b hb, by linarith only [x,y]⟩
  · intro s
    have fit := pool_fit ok large he next s
    exact ⟨fit,fit_bounds fit (fun r hr => ((ok s).2 r hr).2.1) pos⟩

end
end Erdos366.CommonCuts
