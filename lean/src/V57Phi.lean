import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
namespace Erdos366.Phase
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open MvPolynomial

variable {ι R S : Type} [CommRing R] [CommRing S]

/-- Spectral 4328–4330. The new variable D is indexed by none. -/
def phi (P : MvPolynomial ι R) : MvPolynomial (Option ι) R :=
  1 + (1 - X none) * rename some P

variable (P : MvPolynomial ι R) (σ : R →+* S) (z : ι → S) (d : S)
    (A : MvPolynomial (Option ι) R) (b : ℕ)

theorem phi_eval :
    eval₂ σ (Option.elim' d z) (phi P) = 1 + (1-d) * eval₂ σ z P := by
  rw [phi,eval₂_add,eval₂_mul,eval₂_sub,eval₂_one,eval₂_X,eval₂_rename]
  rfl

theorem phi_eval_mul :
    eval₂ σ (Option.elim' d z) (phi P ^ b * A) =
      (1 + (1-d) * eval₂ σ z P) ^ b * eval₂ σ (Option.elim' d z) A := by
  rw [eval₂_mul,eval₂_pow,phi_eval]

theorem phi_eval_one : eval₂ σ (Option.elim' 1 z) (phi P) = 1 := by
  rw [phi_eval,sub_self,zero_mul,add_zero]

theorem phi_zero (h : constantCoeff P = 0) :
    eval₂ σ (Option.elim' d (0 : ι → S)) (phi P) = 1 := by
  rw [phi_eval,eval₂_zero_apply,h,map_zero,mul_zero,add_zero]

/-- This is the entrywise specialization used by Cut.atOne. -/
theorem phi_one : Polynomial.eval 1 (optionEquivLeft R ι (phi P)) = 1 := by
  rw [phi,map_add,map_mul,map_sub,map_one,optionEquivLeft_X_none,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_one,
    Polynomial.eval_X,sub_self,zero_mul,add_zero]

theorem phi_mul_one :
    Polynomial.eval 1 (optionEquivLeft R ι (phi P ^ b * A)) =
      Polynomial.eval 1 (optionEquivLeft R ι A) := by
  rw [map_mul,map_pow,Polynomial.eval_mul,Polynomial.eval_pow,phi_one,one_pow,one_mul]

end
end Erdos366.Phase
