import DB12Pattern

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

abbrev Piece := ℝ × ℝ
def span (b : Piece) : ℝ := b.2-b.1

/-- One interval per consecutive pair, including the tail to R. -/
def pieces (R : ℝ) : ℝ → List ℝ → List Piece
  | u, [] => [(u,R)]
  | u, v::vs => (u,v) :: pieces R v vs

theorem pieces_count (R u : ℝ) (cs : List ℝ) :
    (pieces R u cs).length = cs.length+1 := by
  induction cs generalizing u with
  | nil => rfl
  | cons v vs ih => rw [pieces,List.length_cons,List.length_cons,ih]

theorem pieces_starts (R u : ℝ) (cs : List ℝ) :
    (pieces R u cs).map Prod.fst = u::cs := by
  induction cs generalizing u with
  | nil => rfl
  | cons v vs ih => rw [pieces,List.map_cons,ih]

theorem pieces_total (R u : ℝ) (cs : List ℝ) :
    total span (pieces R u cs) = R-u := by
  induction cs generalizing u with
  | nil => simp [total,span,pieces]
  | cons v vs ih =>
    unfold total at ih ⊢
    rw [pieces,List.map_cons,List.sum_cons,ih]
    unfold span
    dsimp only
    ring

/-- All lower bounds are fixed before R is chosen. -/
theorem clearance {u C : ℝ} {cs : List ℝ} (ord : (u::cs).Pairwise (· < ·))
    (hu : u ≤ C) (top : ∀ v ∈ cs, v < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ, C+1 < R →
      ∀ b ∈ pieces R u cs, u ≤ b.1 ∧ b.2 ≤ R ∧ δ ≤ span b := by
  induction cs generalizing u with
  | nil =>
    refine ⟨1,zero_lt_one,fun R h b hb => ?_⟩
    rw [pieces,List.mem_singleton] at hb
    subst b
    exact ⟨le_rfl,le_rfl,by change 1 ≤ R-u; linarith only [h,hu]⟩
  | cons v vs ih =>
    obtain ⟨lt,next⟩ := List.pairwise_cons.mp ord
    have hv := top v List.mem_cons_self
    have uv := lt v List.mem_cons_self
    obtain ⟨d,p,small⟩ := ih next hv.le (fun t ht => top t (List.mem_cons_of_mem _ ht))
    refine ⟨min (v-u) d,lt_min (sub_pos.mpr uv) p,fun R h b hb => ?_⟩
    rw [pieces,List.mem_cons] at hb
    rcases hb with rfl|q
    · exact ⟨le_rfl,show v ≤ R by linarith only [h,hv],min_le_left _ _⟩
    · obtain ⟨a,e,f⟩ := small R h b q
      exact ⟨uv.le.trans a,e,(min_le_right _ _).trans f⟩

end
end Erdos366.CommonCuts
