import T5Data

/-! Reindex the family of taps after isolating one site. Every index
stays at its original point throughout the equivalence. -/
namespace Erdos366.Prices.Tap
open Erdos366.Prices.Body Erdos366.Prices.Cone Erdos366.Prices.Mixing
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K X D : Type} [Field K] {v : AbsoluteValue K ℝ}

private def oldIndex {B : Finset Plane} (b : Plane) (j : ↥B) : ↥(insert b B) :=
  ⟨j.val, Finset.mem_insert_of_mem j.property⟩

private def newIndex (B : Finset Plane) (b : Plane) : ↥(insert b B) :=
  ⟨b, Finset.mem_insert_self ..⟩

private def isolate (X D : Type) (B : Finset Plane) (b : Plane) (hb : b ∉ B) :
    (X × (↥(insert b B) → D)) ≃ ((X × (↥B → D)) × D) where
  toFun x := ((x.1, fun j => x.2 (oldIndex b j)), x.2 (newIndex B b))
  invFun x := (x.1.1, fun j => if h : j.val = b then x.2
      else x.1.2 ⟨j.val, (Finset.mem_insert.mp j.property).resolve_left h⟩)
  left_inv x := by
    refine Prod.ext rfl ?_
    funext j
    dsimp
    split
    · rename_i h
      exact congrArg x.2 (Subtype.ext h.symm)
    · rfl
  right_inv x := by
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · funext j
      have hj : j.val ≠ b := fun h => hb (h ▸ j.property)
      simp [oldIndex, hj]
    · simp [newIndex]

variable [Finite X] [Finite D]

theorem many_insert (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane X) (F : X → K) (f : X → D) (B : Finset Plane) (b : Plane)
    (hb : b ∉ B) :
    many P L F f (insert b B) =
      cost P (L.prod (sites B D)) (copies F f B) (fun x => f x.1) b := by
  let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
  unfold many cost
  refine p.val_equiv (isolate X D B b hb) ?_ ?_
  · intro a x y h
    exact ⟨⟨h.1, fun j => h.2 (oldIndex b j)⟩, h.2 (newIndex B b)⟩
  · intro x
    have he : (∀ j, x.2 j = f x.1) ↔
        x.2 (newIndex B b) = f x.1 ∧ ∀ j : ↥B, x.2 (oldIndex b j) = f x.1 := by
      refine ⟨fun h => ⟨h _, fun j => h _⟩, ?_⟩
      rintro ⟨hnew,hold⟩ j
      rcases Finset.mem_insert.mp j.property with hj | hj
      · rw [show j = newIndex B b from Subtype.ext hj]
        exact hnew
      · exact hold ⟨j.val, hj⟩
    simp only [copies, record, isolate, Equiv.coe_fn_mk, he, ite_and]
    split_ifs <;> simp_all only [↓reduceIte, implies_true]

theorem many_empty (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane X) (F : X → K) (f : X → D) :
    many P L F f ∅ = P.val L F := by
  let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
  let e : X × (↥(∅ : Finset Plane) → D) ≃ X :=
    { toFun := Prod.fst
      invFun := fun x => (x, fun j => False.elim (Finset.notMem_empty _ j.property))
      left_inv := fun x => Prod.ext rfl (funext fun j => False.elim (Finset.notMem_empty _ j.property))
      right_inv := fun _ => rfl }
  unfold many
  refine p.val_equiv e (L.local_fst _) ?_
  intro x
  exact ite_eq_left fun j => False.elim (Finset.notMem_empty _ j.property)

end
end Erdos366.Prices.Tap
