import B57Poly
import H57Deform
namespace Erdos366.Head
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Chain Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

open MvPolynomial
variable {E : Type} [CommRing E] [Algebra ℚ E]

/-- Spectral 4472–4474. Retain all phase variables, the common multiplier
and every multi-index. No analytic hypothesis enters specialization. -/
theorem head_one (s : R →+* E) (e : n → ι) (a t : ℕ → n → E) (u : n → E)
    (ps : Program ι n R) (B : Matrix n n R) (r : n → MvPolynomial ι R)
    (Z : Matrix n n (MvPolynomial ι R)) (P : MvPolynomial ι R) (b : ℕ)
    (j : n → Fin (b^2)) :
    atOne (Hermite.deform s P b (makeY s e B (poly s a t u ps) r) (makeZ s Z) j) =
      ∏ i, (X (e i) * original a u (ps.map Prod.fst) i) ^ (j i).val := by
  apply Hermite.deform_one s P b _ _ (fun i => X (e i) * original a u (ps.map Prod.fst) i)
  · intro i
    exact (makeY_one s e B (poly s a t u ps) r i).trans
      (congrArg (X (e i) * ·) (congrFun (poly_one s a t u ps) i))
  exact makeZ_one s Z
end
end Erdos366.Head
