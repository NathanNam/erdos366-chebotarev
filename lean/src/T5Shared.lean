import T5Data

/-! Prices 3.5. A different local decoder may be used at each old site.
Shearing the shared label by those local decoders is a permutation on
the entire layout, even off the support of the first tensor. -/
namespace Erdos366.Prices.Tap
open Erdos366.Prices.Body Erdos366.Prices.Cone Erdos366.Prices.Mixing
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K X D : Type} [Field K] {v : AbsoluteValue K ℝ} {A : Finset Plane}

private theorem site_image (A : Finset Plane) :
    Finset.univ.image (fun j : ↥A => j.val) = A := by
  ext x
  simp

theorem base_shared (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (D : Type) [Finite D] [Nonempty D] {A : Finset Plane} (ha : A.Nonempty) :
    P.val (sites A D) (shared ↥A D K) = ↑(circleWidth A * Real.log (Nat.card D)) := by
  let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
  have : Nonempty ↥A := ha.to_subtype
  change p.val (Layout.shared (fun j : ↥A => j.val) D) (shared ↥A D K) = _
  rw [p.val_shared, site_image]

private def extended (A : Finset Plane) (b : Plane) (i : Option ↥A) : Plane :=
  i.elim b (fun j => j.val)

private theorem extended_image (A : Finset Plane) (b : Plane) :
    Finset.univ.image (extended A b) = insert b A := by
  ext x
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_ | i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr i.property
  · rintro (rfl | hx)
    · exact ⟨none,rfl⟩
    · exact ⟨some ⟨x,hx⟩,rfl⟩

variable [AddCommGroup D]

private def shear (g : ↥A → X → D) :
    (X × (↥A → D)) × D ≃ X × (Option ↥A → D) where
  toFun z := (z.1.1, fun i => i.elim z.2 (fun j => g j z.1.1 + z.1.2 j))
  invFun z := ((z.1,fun j => -g j z.1 + z.2 (some j)),z.2 none)
  left_inv z := by
    refine Prod.ext (Prod.ext rfl (funext fun j => ?_)) rfl
    exact neg_add_cancel_left _ _
  right_inv z := by
    refine Prod.ext rfl (funext fun j => ?_)
    cases j with
    | none => rfl
    | some i => exact add_neg_cancel_left _ _

private theorem shear_local (L : Layout Plane X) (g : ↥A → X → D)
    (hg : ∀ j, L.At j.val (g j)) (b : Plane) :
    (loc (L.prod (sites A D)) b D).Local
      (L.prod (Layout.shared (extended A b) D)) (shear g) := by
  intro a x y h
  refine ⟨h.1.1, ?_⟩
  rintro (_ | j) e
  · exact h.2 e
  · change a = j.val at e
    subst a
    exact congrArg₂ (· + ·) (hg j _ _ h.1.1) (h.1.2 j rfl)

private theorem shear_values (F : X → K) (f : X → D) (g : ↥A → X → D)
    (hg : ∀ j x, F x ≠ 0 → f x = g j x) (j : ↥A) (z : (X × (↥A → D)) × D) :
    record (tmul F (shared ↥A D K)) (fun z => f z.1 + z.2 j) z =
      tmul F (shared (Option ↥A) D K) (shear g z) := by
  obtain ⟨⟨x,y⟩,u⟩ := z
  by_cases hx : F x = 0
  · simp [record, shear, hx]
  have he : (∀ i k, (shear g ((x,y),u)).2 i = (shear g ((x,y),u)).2 k) ↔
      u = f x + y j ∧ ∀ i k, y i = y k := by
    constructor
    · intro h
      refine ⟨?_,fun i k => ?_⟩
      · simpa [shear,← hg j x hx] using h none (some j)
      · simpa [shear,← hg i x hx,← hg k x hx] using h (some i) (some k)
    · rintro ⟨rfl,hy⟩
      have hc (i) : (shear g ((x,y),f x + y j)).2 i = f x + y j := by
        cases i with
        | none => rfl
        | some k => exact congrArg₂ (· + ·) (hg k x hx).symm (hy k j)
      exact fun i k => (hc i).trans (hc k).symm
  simp only [record, tmul_apply, shared, he, ite_and, mul_ite, mul_one, mul_zero]
  rfl

theorem mixed_shared [Finite X] [Finite D] (hv : IsNonarchimedean v)
    (P : Functional circleWidth v) (L : Layout Plane X) (F : X → K) (f : X → D)
    {A : Finset Plane} (hr : Readable L F f A) (j : ↥A) (b : Plane) :
    cost P (L.prod (sites A D)) (tmul F (shared ↥A D K)) (fun z => f z.1 + z.2 j) b =
      P.val L F + ↑(circleWidth (insert b A) * Real.log (Nat.card D)) := by
  let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
  choose g hg he using fun i : ↥A => hr i.val i.property
  calc
    _ = p.val (L.prod (Layout.shared (extended A b) D))
          (tmul F (shared (Option ↥A) D K)) :=
      p.val_equiv (shear g) (shear_local L g hg b) (shear_values F f g he j)
    _ = _ := by
      rw [p.val_tmul, p.val_shared, extended_image]
      rfl

#print axioms mixed_shared
#print axioms base_shared
end
end Erdos366.Prices.Tap
