import C5Data

/-! Prices.tex, lines 2065–2068. Regrouping the standard body with its
rear taps gives one independent shared label per variable. -/

namespace Erdos366.Prices.Cone
open Erdos366.Prices.Body OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K I : Type} [Field K] {v : AbsoluteValue K ℝ}

/-- At each variable, the extra slot none carries the standard tap. -/
private def gather (X J : I → Type) :
    ((∀ i, X i) × (∀ i, J i → X i)) ≃ (∀ i, Option (J i) → X i) where
  toFun a i j := j.elim (a.1 i) (a.2 i)
  invFun f := (fun i => f i none, fun i j => f i (some j))
  left_inv _ := rfl
  right_inv f := by funext i j; cases j <;> rfl

private def sites {A : Type} (u : Plane) (z : A → Plane) (j : Option A) : Plane :=
  j.elim u z

private theorem sites_image {A : Type} [Fintype A] (u : Plane) (z : A → Plane) :
    Finset.univ.image (sites u z) = insert u (Finset.univ.image z) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_ | j, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j,rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some j, rfl⟩

private theorem gather_local (X J : I → Type) (z : ∀ i, J i → Plane) (u : Plane) :
    ((Layout.atom u (∀ i, X i)).prod (rearLayout X J z)).Local
      (Layout.pi fun i => Layout.shared (sites u (z i)) (X i)) (gather X J) := by
  intro a x y h i j he
  cases j with
  | none => exact congrFun (h.1 he) i
  | some j => exact h.2 i j he

private theorem gather_values [Fintype I] (X : I → Type) [∀ i, Fintype (X i)] (J : I → Type)
    (a : (∀ i, X i) × (∀ i, J i → X i)) :
    single (standard X) (backs X J) a =
      tpi (fun i => shared (Option (J i)) (X i) K) (gather X J a) := by
  obtain ⟨x,y⟩ := a
  have h : (∀ i j k, gather X J (x,y) i j = gather X J (x,y) i k) ↔ y = (fun i _ => x i) := by
    constructor
    · intro e
      exact funext fun i => funext fun j => e i (some j) none
    · rintro rfl i j k
      cases j <;> cases k <;> rfl
  simp only [tpi_apply, shared, Fintype.prod_ite_zero, h, Finset.prod_const_one]
  unfold single
  rw [Finset.sum_eq_single x]
  · simp [standard, backs]
  · intro d _ hd
    simp [standard, Ne.symm hd]
  · simp

/-- The standard reference value at a common tap site with the actual
rear positions. Repetitions within or across lists of sites are allowed. -/
theorem standard_price [Fintype I] (p : Price circleWidth v)
    (X : I → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (J : I → Type) [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    (z : ∀ i, J i → Plane) (u : Plane) :
    p.val ((Layout.atom u (∀ i, X i)).prod (rearLayout X J z))
      (single (standard X) (backs X J)) =
      ↑(∑ i, circleWidth (insert u (Finset.univ.image (z i))) * Real.log (Fintype.card (X i))) := by
  calc
    _ = p.val (Layout.pi fun i => Layout.shared (sites u (z i)) (X i))
          (tpi fun i => shared (Option (J i)) (X i) K) :=
      p.val_equiv (gather X J) (gather_local X J z u) (gather_values X J)
    _ = _ := by
      rw [p.val_tpi, WithBot.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [p.val_shared, sites_image, Nat.card_eq_fintype_card]

end
end Erdos366.Prices.Cone
