import DB12Extend

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

variable {α σ : Type} [Fintype σ]

theorem pieces_exact (R a : ℝ) (cs : List ℝ) :
    Exact Prod.fst span (pieces R a cs) a R := by
  induction cs generalizing a with
  | nil => simp [pieces,Exact,span]
  | cons b bs ih =>
    rw [pieces,Exact,show a+span (a,b)=b by change a+(b-a)=b;ring]
    exact ⟨rfl,ih b⟩

theorem distinct {U : List Piece} {a b : ℝ} (tiles : Exact Prod.fst span U a b)
    (pos : ∀ r ∈ U, 0 < span r) : U.Nodup := by
  induction U generalizing a with
  | nil => exact List.nodup_nil
  | cons r rs ih =>
    obtain ⟨eq,fit⟩ := tiles
    have p := fun t (ht : t ∈ rs) => pos t (List.mem_cons_of_mem _ ht)
    refine List.nodup_cons.mpr ⟨?_,ih fit p⟩
    intro hr
    have h := ((exact_bounds fit p).2 r hr).1
    linarith only [eq,h,pos r List.mem_cons_self]

/-- Prefix through group n, in compressed coordinates. -/
def pool (lo w : α → ℝ) (P : σ → List α) (D : ℕ → ℝ) (e n : ℕ) :=
  common lo w P (D 0) ++ layers D e n

theorem pool_prefix (lo w : α → ℝ) (P : σ → List α) (D : ℕ → ℝ) (e : ℕ)
    {n k : ℕ} (hn : n ≤ k) :
    ∃ W, pool lo w P D e k = pool lo w P D e n ++ W := by
  obtain ⟨W,eq⟩ := prefix_layers D e hn
  exact ⟨W,by rw [pool,pool,eq,List.append_assoc]⟩

theorem pool_exact (lo w : α → ℝ) (P : σ → List α) (D : ℕ → ℝ) {e : ℕ}
    (he : 0 < e) (n : ℕ) :
    Exact Prod.fst span (pool lo w P D e n) 0 (D n) :=
  exact_append (pieces_exact _ _ _) (layers_spec D he n).2.1

theorem pool_size (lo w : α → ℝ) (P : σ → List α) (D : ℕ → ℝ) {e : ℕ}
    (he : 0 < e) (n : ℕ) :
    (pool lo w P D e n).length ≤ (∑ s, (P s).length)+1+n*e := by
  rw [pool,List.length_append,(layers_spec D he n).1,common,pieces_count]
  exact Nat.add_le_add_right (Nat.succ_le_succ (cuts_count lo w P)) _

end
end Erdos366.CommonCuts
