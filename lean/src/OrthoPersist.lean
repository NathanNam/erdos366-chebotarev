import OrthoMix

/-! Every increasing event creates a scalar row with a prescribed
symmetric part. Later events leave those entries unchanged. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Interlace GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

section
variable {I S T K : Type} [Field K] [Fintype I] [Fintype S] [Fintype T]
    [DecidableEq I] [DecidableEq S] [DecidableEq T]

theorem old_left (M : Matrix (I ⊕ S) (I ⊕ S) K)
    (B : Matrix T I K) (C : Matrix I T K) (up : Bool) (i : S) (j : I) :
    (older T M * recent S (exchange up B C)) (.inr (.inl i)) (.inl j) =
      M (.inr i) (.inl j) := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
  cases up <;> simp [older,recent,fresh,prior,liftBasis,exchange,Matrix.one_apply]

theorem new_left (M : Matrix (I ⊕ S) (I ⊕ S) K)
    (B : Matrix T I K) (C : Matrix I T K) (up : Bool) (hu : up = true)
    (i : T) (j : I) :
    (older T M * recent S (exchange up B C)) (.inr (.inr i)) (.inl j) = B i j := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [hu,older,recent,fresh,prior,liftBasis,exchange,Matrix.one_apply]

end

namespace Net
variable {K Z : Type} [Field K] [NumberField K] {n : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {e : Event (Aut K)}

def Carries (A : Net K Z n) (f : Fin (n+1) → K) :=
  ∃ j : A.S, ∀ l, A.X (.inr j) (.inl l) = f l

theorem carries_extend (x y c d : K) (p : Z → Spec) (cl : Z → Aut K)
    (A : Net K Z n) (v : State Z n) (es : List (Event (Aut K)))
    {f : Fin (n+1) → K} (h : A.Carries f) :
    (extend p cl x y c d A v es).Carries f := by
  induction es generalizing v A with
  | nil => exact h
  | cons e es ih =>
    rw [extend]
    apply ih
    obtain ⟨j,hj⟩ := h
    refine ⟨Sum.inl j,fun l => ?_⟩
    exact (old_left A.X (pick (e.Selected p cl n) (mono n x y c d e.who))
      (place (e.Selected p cl n) (mono n d (-y) (-c) x e.who)) e.up j l).trans (hj l)

theorem carries_selected (x y c d : K) (A : Net K Z n) (v : State Z n)
    {es : List (Event (Aut K))} (hm : e ∈ es) (hu : e.up = true)
    {i : Fin (n+1)} (hi : e.Selected p cl n i) :
    (extend p cl x y c d A v es).Carries (mono n x y c d e.who i) := by
  induction es generalizing v A with
  | nil => simp at hm
  | cons u es ih =>
    rw [extend]
    rcases List.mem_cons.mp hm with rfl|hm
    · apply carries_extend
      refine ⟨Sum.inr (⟨i,hi⟩ : e.Aux p cl n),fun l => ?_⟩
      exact new_left A.X (pick (e.Selected p cl n) (mono n x y c d e.who))
        (place (e.Selected p cl n) (mono n d (-y) (-c) x e.who)) e.up hu ⟨i,hi⟩ l
    · exact ih _ _ hm

theorem persist (x y c d : K) {es : List (Event (Aut K))} (hm : e ∈ es)
    (hu : e.up = true) {i : Fin (n+1)} (hi : e.Selected p cl n i) :
    let A := matrix n p cl x y c d es
    ∃ j : A.S, ∀ l, A.X (.inr j) (.inl l) = mono n x y c d e.who i l :=
  carries_selected x y c d (beginNet K Z n) (start p n) hm hu hi

end Net
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Net.carries_extend
#print axioms Net.carries_selected
#print axioms Net.persist
