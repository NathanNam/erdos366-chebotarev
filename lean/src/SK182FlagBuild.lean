import SK182FlagSlice

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField OAI.NumberTheory.Beal
open Erdos366.ManyBlocks Erdos366.BlockFlag Erdos366.TwoBlocks Erdos366.HeadBlock

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 7500

variable {A : Type} [CommRing A]

/-- A sorted integral flag with entries confined to equal-priority
pairs admits a genuine snoc plan. No new coordinate permutation,
freeness assumption on subblocks, or nonempty-block condition. -/
theorem assemblePlan182 {k m : ℕ} (r : Fin m → ℕ) (u : Fin m → ℝ)
    (R : Mat m A) (hk : 0 < k) (hr : Monotone r)
    (hlt : ∀ i, r i < k) (hR : IsUnit R)
    (hz : ∀ i j, r i ≠ r j → R i j = 0) :
    ∃ B : Erdos366.ManyBlocks.Plan k m, ∃ X : Bases A B,
      (assemble B X).val = R ∧ owner B = r ∧
      ∀ t : ℕ → ℝ, ∀ i, shifted B t i = t (r i) + u i := by
  induction k generalizing m with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k ih =>
    cases k with
    | zero =>
      have h0 : ∀ i, r i = 0 := fun i => Nat.le_zero.mp (Nat.le_of_lt_succ (hlt i))
      refine ⟨.one u,⟨R,hR⟩,rfl,funext fun i => (h0 i).symm,fun t i => ?_⟩
      rw [h0]
      rfl
    | succ k =>
      obtain ⟨a,ha,cut⟩ := boundary182 r hr (k+1)
      obtain ⟨c,he⟩ := Nat.exists_eq_add_of_le ha
      subst m
      let f : Fin a → Fin (a+c) := Fin.castAdd c
      let g : Fin c → Fin (a+c) := Fin.natAdd a
      have h₁ (i : Fin a) : r (f i) < k+1 := (cut _).mpr i.isLt
      have h₂ (j : Fin c) : r (g j) = k+1 := by
        refine le_antisymm (Nat.le_of_lt_succ (hlt _)) (le_of_not_gt fun h => ?_)
        exact (Nat.not_lt_of_ge (Nat.le_add_right a j.val)) ((cut _).mp h)
      let R₁ := R.submatrix f f
      let R₂ := R.submatrix g g
      have hsplit : two R₁ R₂ = R := by
        refine partition182 R fun i j => ?_
        have hlt' : r (f i) < r (g j) := (h₁ i).trans_eq (h₂ j).symm
        exact ⟨hz _ _ hlt'.ne, hz _ _ hlt'.ne'⟩
      have hu := unitParts182 R₁ R₂ (hsplit.symm ▸ hR)
      obtain ⟨B,X,hX,howner,hshift⟩ := ih (r ∘ f) (u ∘ f) R₁ (Nat.succ_pos _)
        (fun i j h => hr (show f i ≤ f j from h)) h₁ hu.1
        (fun i j h => hz (f i) (f j) h)
      refine ⟨B.snoc (u ∘ g), (X,⟨R₂,hu.2⟩), ?_, ?_, ?_⟩
      · change two (assemble B X).val R₂ = _
        rw [hX,hsplit]
      · funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [owner,Fin.append_left,howner]
          rfl
        · rw [owner,Fin.append_right]
          exact (h₂ j).symm
      · intro t i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [shifted,Fin.append_left,hshift]
          rfl
        · rw [shifted,Fin.append_right]
          change t (k+1) + u (g j) = t (r (g j)) + u (g j)
          rw [h₂]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.assemblePlan182
