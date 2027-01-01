import H57Matrix
import H57Source
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n]

open Matrix Erdos366.Phase
variable {ι R F : Type} [CommRing R] [CommRing F] [Algebra ℚ F]
variable (s : R →+* F) (P : MvPolynomial ι R)
variable (b : ℕ) (y : n → MvPolynomial (Option ι) F)
  (Z : Matrix n n (MvPolynomial (Option ι) F))

def deform (j : n → Fin (b^2)) :=
  (MvPolynomial.map s (phi P))^b * hermiteR b y Z (indexOf b j)

def atOne : MvPolynomial (Option ι) F →+* MvPolynomial ι F :=
  (Polynomial.evalRingHom 1).comp (optionEquivLeft F ι).toRingHom

/-- Formal specialization, retaining the remaining polynomial variables. -/
theorem deform_one (w : n → MvPolynomial ι F) (hy : ∀ i, atOne (y i) = w i)
    (hz : ∀ i j, atOne (Z i j) = 0) (j : n → Fin (b^2)) :
    atOne (deform s P b y Z j) = ∏ i, w i ^ (j i).val := by
  refine (lift_one P s (hermiteR b y Z (indexOf b j)) b).trans ?_
  refine (hermiteR_specialize atOne b y Z (indexOf b j) hz).trans ?_
  exact Finset.prod_congr rfl fun i _ => by rw [hy]; rfl

variable (τ : R →+* ℂ) (κ : F →+* ℂ) (z : ι → ℂ) (d : ℂ)

omit [DecidableEq n] in
theorem deform_eval (hs : κ.comp s = τ) (j : n → Fin (b^2)) :
    let ev := eval₂ κ (Option.elim' d z)
    ev (deform s P b y Z j) =
      value τ P z d ^ b * hermite b (ev ∘ y) (Z.map ev) (indexOf b j) := by
  intro ev
  rw [deform]
  exact (lift_eval τ P s κ _ b hs z d).trans
    (congrArg _ (hermiteR_eval₂ κ (Option.elim' d z) b y Z _))

theorem deform_cost (hs : κ.comp s = τ) (c : ℝ) :
    let ev := eval₂ κ (Option.elim' d z)
    Real.log (frobenius (fun j : n → Fin (b^2) =>
      (Real.exp (-(b : ℝ) * ∑ i, penalty c ((j i).val / (b : ℝ))) : ℂ) *
        ev (deform s P b y Z j))) =
      cost c b (ev ∘ y) (Z.map ev) (value τ P z d) := by
  intro ev
  unfold cost
  congr 2
  funext j
  unfold ev
  rw [deform_eval s P b y Z τ κ z d hs, mul_left_comm]
  rfl

end
end Erdos366.Hermite
