import BO78Matrix

namespace Erdos366.RingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open scoped Classical
open Polynomial

variable {O V β : Type} [CommRing O] {b : ℕ}

/-- Coordinates of a global element in the full power basis. -/
theorem vector_onto [Nontrivial O] (hb : 0 < b) (δ : O) :
    Function.Surjective (vector b δ) := by
  intro y
  let e := AdjoinRoot.powerBasis' (monic_eqn hb δ)
  have H (m : ℕ) (hm : e.dim = m) :
      ∃ x : Fin m → O, ∑ j, base b δ (x j) * root b δ ^ j.val = y := by
    subst m
    refine ⟨fun i => e.basis.repr y i,?_⟩
    have q := e.basis.sum_repr y
    simp only [e.basis_eq_pow,Algebra.smul_def,AdjoinRoot.algebraMap_eq] at q
    exact q
  exact H b (by change (X ^ b - C δ).natDegree = b;exact natDegree_X_pow_sub_C)

theorem representatives {U W : Type} (f : U → W) (hf : Function.Surjective f) :
    ∃ L : Set U, Function.Bijective (fun x : L => f x.val) := by
  choose g hg using hf
  refine ⟨Set.range g,?_,fun w => ⟨⟨g w,⟨w,rfl⟩⟩,hg w⟩⟩
  rintro ⟨_,w,rfl⟩ ⟨_,u,rfl⟩ eq
  change f (g w) = f (g u) at eq
  rw [hg,hg] at eq
  subst w
  rfl

/-- Only the residue bijections. No upper bound on the representatives. -/
theorem raw_letters [Nontrivial O] (A : Sites O V b)
    (sur : ∀ n : V → ℕ, Function.Surjective (reduction A n)) (d : β → V → ℕ) :
    ∃ L : β → Set (Fin b → O), Labels A (fun _ => 1) L d := by
  choose L hL using fun l => representatives (reduction A (d l) ∘ vector b A.delta)
    ((sur (d l)).comp (vector_onto A.pos A.delta))
  refine ⟨L,fun l => ?_⟩
  have eq : digitsAt A (fun _ => 1) L d l =
      fun x : L l => reduction A (d l) (vector b A.delta x.val) := by
    funext x
    rw [local_eq_global,transformed,Matrix.one_mulVec]
  rw [eq]
  exact hL l

end
end Erdos366.RingGate
