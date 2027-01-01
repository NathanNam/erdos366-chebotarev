import ChainEnd

/-! Orthogonal direct sums of previously factored matrices preserve
volume. The active row types in the summands can depend on the index.
No nonemptiness assumption on the family or its fibers is required. -/
namespace Global366.SlotEnergy.Component.Volume
open Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

private def singleFiber {I : Type} [DecidableEq I] (J : I → Type) (k : I) :
    (J k ⊕ (Σ i : {i // i ≠ k}, J i.val)) ≃ Sigma J where
  toFun := Sum.elim (fun a => ⟨k,a⟩) (fun b => ⟨b.1.val,b.2⟩)
  invFun z := if h : z.1 = k then Sum.inl (h ▸ z.2)
    else Sum.inr ⟨⟨z.1,h⟩,z.2⟩
  left_inv z := by
    rcases z with a | ⟨⟨i,hi⟩,a⟩
    · simp
    · simp [hi]
  right_inv z := by
    obtain ⟨i,a⟩ := z
    by_cases h : i=k
    · subst i; simp
    · simp [h]

private theorem joinFiber {I : Type} [Fintype I] [DecidableEq I] {J : I → Type}
    [∀ i, Fintype (J i)] (A : ∀ i, Matrix (J i) (J i) ℂ) (k : I)
    (ha : Built (A k))
    (hb : Built (blockDiagonal' fun i : {i // i ≠ k} => A i.val)) :
    Built (blockDiagonal' A) := by
  let e := singleFiber J k
  have hp := (Built.split ha hb 0).reorder e e
  convert hp using 1
  ext x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  rw [Matrix.reindex_apply,Matrix.submatrix_apply,e.symm_apply_apply,e.symm_apply_apply]
  rcases x with a | ⟨⟨i,hi⟩,a⟩ <;> rcases y with b | ⟨⟨j,hj⟩,b⟩
  · exact blockDiagonal'_apply_eq A k a b
  · exact blockDiagonal'_apply_ne A a b (Ne.symm hj)
  · exact blockDiagonal'_apply_ne A a b hi
  · by_cases he : i = j
    · subst j
      simp [e,singleFiber]
    · have hne : (⟨i,hi⟩ : {i // i ≠ k}) ≠ ⟨j,hj⟩ := fun h => he (congrArg Subtype.val h)
      exact (blockDiagonal'_apply_ne A a b he).trans
        (blockDiagonal'_apply_ne (fun i : {i // i ≠ k} => A i.val) a b hne).symm

private theorem familyBound (n : ℕ) {I : Type} [Fintype I] [DecidableEq I] {J : I → Type}
    [∀ i, Fintype (J i)] (A : ∀ i, Matrix (J i) (J i) ℂ)
    (h : ∀ i, Built (A i)) (hc : Fintype.card I ≤ n) :
    Built (blockDiagonal' A) := by
  induction n generalizing I with
  | zero =>
    apply Built.orthogonal
    ext x
    exact ((Nat.not_lt_of_ge hc) (Fintype.card_pos_iff.mpr ⟨x.1⟩)).elim
  | succ n ih =>
    rcases isEmpty_or_nonempty I with he | hne
    · apply Built.orthogonal
      ext x
      exact (he.false x.1).elim
    obtain ⟨k⟩ := hne
    apply joinFiber A k (h k)
    apply ih _ (fun i => h i.val)
    exact Nat.le_of_lt_succ ((Fintype.card_subtype_lt (p:=fun i => i ≠ k)
      (x:=k) (not_not.mpr rfl)).trans_le hc)

theorem Built.family {I : Type} [Fintype I] [DecidableEq I] {J : I → Type}
    [∀ i, Fintype (J i)] (A : ∀ i, Matrix (J i) (J i) ℂ) (h : ∀ i, Built (A i)) :
    Built (Matrix.blockDiagonal' A) :=
  familyBound (Fintype.card I) A h le_rfl

end
end Global366.SlotEnergy.Component.Volume
#print axioms Global366.SlotEnergy.Component.Volume.Built.family
