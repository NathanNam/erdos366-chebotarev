import Projection78
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace Erdos366.CollisionGate
noncomputable section
open scoped Classical
open Matrix Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {F : Type} [Field F] {b : ℕ}

abbrev Seed (F : Type) [Field F] (b : ℕ) := Matrix.GeneralLinearGroup (Fin b) F

def action (F : Type) [Field F] (b : ℕ) :
    Seed F b ≃* ((Fin b → F) ≃ₗ[F] (Fin b → F)) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv F _)

theorem action_apply (g : Seed F b) (x : Fin b → F) :
    action F b g x = g.val *ᵥ x := rfl

theorem move {x y : Fin b → F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : Seed F b, action F b g x = y := by
  let e := LinearEquiv.toSpanNonzeroSingleton F (Fin b → F) x hx
  let f := LinearEquiv.toSpanNonzeroSingleton F (Fin b → F) y hy
  obtain ⟨u,h⟩ := Submodule.exists_linearEquiv_restrict_eq (e.symm.trans f)
  refine ⟨(action F b).symm u,?_⟩
  rw [MulEquiv.apply_symm_apply]
  have w := h (e 1)
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at w
  simpa only [e,f,LinearEquiv.toSpanNonzeroSingleton_one] using w.symm

variable [Fintype F]

def total (f : (Fin b → F) → ℝ) (x : Fin b → F) : ℝ :=
  ∑ g : Seed F b, f (action F b g x)

theorem invariant (f : (Fin b → F) → ℝ) {x y : Fin b → F} (hx : x ≠ 0) (hy : y ≠ 0) :
    total f y = total f x := by
  obtain ⟨g,rfl⟩ := move hx hy
  unfold total
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight g) (fun s => f (action F b s x)))
  refine sum_congr rfl fun s _ => ?_
  change f _ = f (action F b (s*g) x)
  rw [map_mul]
  rfl

/-- Each nonzero vector has the same orbit sum, with the zero term removed exactly. -/
theorem orbit_count (f : (Fin b → F) → ℝ) {x : Fin b → F} (hx : x ≠ 0) :
    ((Fintype.card F:ℝ)^b-1)*total f x =
      Fintype.card (Seed F b) * ((∑ y, f y) - f 0) := by
  have u : ∑ y, total f y = (Fintype.card (Seed F b):ℝ) * ∑ y, f y := by
    unfold total
    rw [sum_comm]
    have w (g : Seed F b) : (∑ y, f (action F b g y)) = ∑ y, f y :=
      (action F b g).toEquiv.sum_comp f
    simp only [w,sum_const,card_univ,nsmul_eq_mul]
  have v (y : Fin b → F) : total f y = total f x +
      (if y = 0 then (Fintype.card (Seed F b):ℝ) * f 0 - total f x else 0) := by
    by_cases h : y = 0
    · subst y
      rw [ite_eq_left rfl,add_sub_cancel]
      simp [total]
    · rw [ite_eq_right h,add_zero,invariant f hx h]
  conv_lhs at u => arg 2; ext y; rw [v]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow,sum_ite_eq',mem_univ,ite_true] at u
  linarith

end
end Erdos366.CollisionGate
