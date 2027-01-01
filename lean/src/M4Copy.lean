import M4Data

/-! Prices 1752–1762. Discarding, duplicating and changing a tap at a single site. -/
namespace Erdos366.Prices.Mixing
open Erdos366.Prices.Body Erdos366.Prices.Cone
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K A D : Type} [Field K] {v : AbsoluteValue K ℝ}
    [Finite A] [Finite D]

/-- Contract the extra index against the all-ones vector. -/
theorem le_cost (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane A) (F : A → K) (f : A → D) (b : Plane) :
    P.val L F ≤ cost P L F f b := by
  let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
  let := Fintype.ofFinite D
  have h := p.val_contract_le L (Layout.atom b D) (record F f)
  have he : (fun x => ∑ y, record F f (x,y)) = F := by
    ext x
    simp [record]
  rw [he] at h
  exact h

/-- Repeating any label computed from the data at this site is free. -/
theorem copy_at (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane A) (F : A → K) {a : Plane} {f : A → D} (h : L.At a f) :
    cost P L F f a = P.val L F := by
  let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
  refine le_antisymm ?_ (le_cost hv P L F f a)
  have hf := h.local_atom.comp (L.local_fst (Layout.atom a D))
  refine p.val_le_of_pull_mul (L.local_fst (Layout.atom a D))
    (Layout.pure_eq (L.local_snd (Layout.atom a D)) hf) ?_ ?_
  · intro x
    split <;> simp
  · intro x
    simp [record]

/-- At a site already recording g, subtraction of g from the tap index
is a reversible local change of coordinates. -/
theorem add_swap [AddCommGroup D] (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane A) (F : A → K) {b : Plane} (f : A → D) {g : A → D} (hg : L.At b g) :
    cost P L F (fun x => f x + g x) b = cost P L F f b := by
  let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
  let e : A × D ≃ A × D :=
    { toFun := fun x => (x.1, x.2 - g x.1)
      invFun := fun x => (x.1, x.2 + g x.1)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  unfold cost
  refine p.val_equiv e ?_ ?_
  · intro a x y h
    refine ⟨h.1, ?_⟩
    intro ha
    subst a
    exact congrArg₂ (· - ·) (h.2 rfl) (hg _ _ h.1)
  · intro x
    simp [e, record, sub_eq_iff_eq_add]

end
end Erdos366.Prices.Mixing
