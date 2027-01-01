import DB12Runs

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

/-- The tail of the common stock through symbol n. The run with
zero-based index i is group i+1 in the source. -/
def layers (D : ℕ → ℝ) (e : ℕ) : ℕ → List Piece
  | 0 => []
  | n+1 => layers D e n ++ run (D n) (step D e n) e

theorem layers_spec (D : ℕ → ℝ) {e : ℕ} (he : 0 < e) (n : ℕ) :
    (layers D e n).length = n*e ∧
    Exact Prod.fst span (layers D e n) (D 0) (D n) ∧
    ∀ b ∈ layers D e n, ∃ i < n, span b = step D e i := by
  induction n with
  | zero => simp [layers,Exact]
  | succ n ih =>
    rw [layers,List.length_append,ih.1,(run_spec _ _ e).1,Nat.succ_mul]
    refine ⟨rfl,exact_append ih.2.1 (one_run D he n),?_⟩
    intro b hb
    rcases List.mem_append.mp hb with h|h
    · obtain ⟨i,hi,eq⟩ := ih.2.2 b h
      exact ⟨i,by omega,eq⟩
    · exact ⟨n,by omega,(run_spec _ _ _).2.2 b h⟩

theorem prefix_layers (D : ℕ → ℝ) (e : ℕ) {s k : ℕ} (hs : s ≤ k) :
    ∃ W, layers D e k = layers D e s ++ W := by
  induction k,hs using Nat.le_induction with
  | base => exact ⟨[],by rw [List.append_nil]⟩
  | succ n _ ih =>
    obtain ⟨W,hW⟩ := ih
    exact ⟨W ++ run (D n) (step D e n) e, by rw [layers,hW,List.append_assoc]⟩

theorem layers_pos {D : ℕ → ℝ} {e k : ℕ} (he : 0 < e)
    (inc : ∀ i < k, 1 ≤ step D e i) :
    ∀ b ∈ layers D e k, 1 ≤ span b := by
  intro b hb
  obtain ⟨i,hi,eq⟩ := (layers_spec D he k).2.2 b hb
  rw [eq]
  exact inc i hi

end
end Erdos366.CommonCuts
