import BO78Global
namespace Erdos366.CoordinateGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Polynomial Erdos366.RingGate
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S] {b : ℕ}

/-- The monic basis survives arbitrary base change. In particular, neither
a domain nor a field hypothesis is needed on the finite coefficients. -/
theorem complete_basis (hb : 0 < b) (δ : R) : Function.Bijective (vector b δ) := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    have hi : Subsingleton (Extension b δ) := by
      apply subsingleton_of_zero_eq_one
      simpa only [map_zero,map_one] using congrArg (base b δ) (Subsingleton.elim (0 : R) 1)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
  | inr h =>
    let q := AdjoinRoot.powerBasis' (monic_eqn hb δ)
    have aux (m : ℕ) (hm : q.dim = m) :
        Function.Bijective (fun x : Fin m → R => ∑ i, base b δ (x i) * root b δ ^ i.val) := by
      subst m
      have s : (fun x : Fin q.dim → R => ∑ i, base b δ (x i) * root b δ ^ i.val) =
          q.basis.equivFun.symm := by
        ext x
        rw [Module.Basis.equivFun_symm_apply]
        simp only [q.basis_eq_pow,Algebra.smul_def,AdjoinRoot.algebraMap_eq]
        rfl
      rw [s]
      exact q.basis.equivFun.symm.bijective
    exact aux b (by change (X ^ b - C δ).natDegree = b; exact natDegree_X_pow_sub_C)

theorem finite_ring [Finite R] (hb : 0 < b) (δ : R) : Finite (Extension b δ) :=
  Finite.of_surjective _ (complete_basis hb δ).2

def basis_map (hb : 0 < b) (δ : R) : (Fin b → R) ≃+ Extension b δ where
  toEquiv := Equiv.ofBijective _ (complete_basis hb δ)
  map_add' x y := by
    change vector b δ (x+y) = vector b δ x + vector b δ y
    simp only [vector,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]

def coeff (hb : 0 < b) (δ : R) (k : Fin b) : Extension b δ →+ R where
  toFun z := (basis_map hb δ).symm z k
  map_zero' := by simp
  map_add' _ _ := by simp

theorem read_vector (hb : 0 < b) (δ : R) (k : Fin b) (x : Fin b → R) :
    coeff hb δ k (vector b δ x) = x k :=
  congrFun ((basis_map hb δ).symm_apply_apply x) k

theorem specialize (hb : 0 < b) (δ : R) (f : R →+* S) (k : Fin b) (z : Extension b δ) :
    coeff hb (f δ) k (extend b δ f z) = f (coeff hb δ k z) := by
  obtain ⟨x,rfl⟩ := (complete_basis hb δ).2 z
  rw [extend_vector,read_vector,read_vector]
  rfl

end
end Erdos366.CoordinateGate
