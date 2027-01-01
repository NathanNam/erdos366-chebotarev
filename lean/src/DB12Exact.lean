import DB12Pieces

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

variable {α : Type}

/-- The exact starting points and cumulative endpoint. The labels
may be repeated and are not identified as a set. -/
def Exact (pos wid : α → ℝ) : List α → ℝ → ℝ → Prop
  | [], a, b => b = a
  | r::rs, a, b => pos r = a ∧ Exact pos wid rs (a+wid r) b

theorem exact_bounds {pos wid : α → ℝ} {P : List α} {a b : ℝ}
    (h : Exact pos wid P a b) (p : ∀ r ∈ P, 0 < wid r) :
    a ≤ b ∧ ∀ r ∈ P, a ≤ pos r ∧ pos r + wid r ≤ b := by
  induction P generalizing a with
  | nil => exact ⟨le_of_eq (Eq.symm h),by simp⟩
  | cons r rs ih =>
    obtain ⟨eq,rest⟩ := h
    have hw := p r List.mem_cons_self
    obtain ⟨le,mem⟩ := ih rest (fun t ht => p t (List.mem_cons_of_mem _ ht))
    refine ⟨by linarith only [le,hw],fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl|h'
    · exact ⟨eq.ge,by rw [eq];exact le⟩
    · obtain ⟨l,u⟩ := mem t h'
      exact ⟨by linarith only [hw,l],u⟩

def whereAt (lo : α → ℝ) (d : ℝ → ℝ) : α ⊕ Piece → ℝ :=
  Sum.elim lo (fun b => d b.1)

def lengthOf (w : α → ℝ) : α ⊕ Piece → ℝ := Sum.elim w span

def stock (P : List α) (U : List Piece) : List (α ⊕ Piece) :=
  P.map Sum.inl ++ U.map Sum.inr

/-- A valid order consumes every entry once and joins exactly. -/
def FitsOrder (lo w : α → ℝ) (d : ℝ → ℝ) (P : List α) (U : List Piece)
    (a b : ℝ) : Prop :=
  ∃ L, L.Perm (stock P U) ∧ Exact (whereAt lo d) (lengthOf w) L a b

theorem take_pattern {lo w : α → ℝ} {d : ℝ → ℝ} {P : List α} {U : List Piece}
    {a b : ℝ} (r : α) (h : lo r = a)
    (fit : FitsOrder lo w d P U (a+w r) b) :
    FitsOrder lo w d (r::P) U a b := by
  obtain ⟨L,perm,ok⟩ := fit
  exact ⟨Sum.inl r :: L,perm.cons _,h,ok⟩

theorem take_filler {lo w : α → ℝ} {d : ℝ → ℝ} {P : List α} {U : List Piece}
    {a b : ℝ} (r : Piece) (h : d r.1 = a)
    (fit : FitsOrder lo w d P U (a+span r) b) :
    FitsOrder lo w d P (r::U) a b := by
  obtain ⟨L,perm,ok⟩ := fit
  refine ⟨Sum.inr r :: L,?_,h,ok⟩
  unfold stock at *
  rw [List.map_cons]
  exact (perm.cons _).trans List.perm_middle.symm

end
end Erdos366.CommonCuts
