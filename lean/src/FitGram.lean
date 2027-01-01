import FitSquare
import Mathlib.Analysis.Matrix.Order
namespace Erdos366.GraphFit
open Erdos366.DMap
open Global366 Global366.SlotEnergy Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange
open Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith NumberField
open Profile366 Weighted93 Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 15000

open Erdos366.DMapCheck Filter
open scoped Topology ComplexConjugate

variable {F : Type} [Field F] [NumberField F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

variable (d : Presentation x y P S L n) {A : Residual F n S} {g : ℕ → Padding d}

open Matrix
open scoped MatrixOrder ComplexOrder

private theorem gram_eval {U V : Type} [Fintype U] [Fintype V] (M : Matrix U V ℂ) (w : V → ℂ) :
    star w ⬝ᵥ (Mᴴ * M) *ᵥ w = ((∑ j, ‖(M *ᵥ w) j‖^2 : ℝ) : ℂ) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [Pi.star_apply, starRingEnd_apply, Complex.ofReal_pow] using
    Complex.conj_mul' ((M *ᵥ w) i)

private theorem diag_eval (w : Coord n S → ℂ) :
    star w ⬝ᵥ (Matrix.diagonal (fun i => (coordWeight i:ℂ))) *ᵥ w = (dualSquare w:ℂ) := by
  rw [dualSquare_eq, Complex.ofReal_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, mul_left_comm, Complex.ofReal_mul, Complex.ofReal_pow]
  exact congrArg ((coordWeight i:ℂ) * ·) (Complex.conj_mul' (w i))

theorem gram_completion {I : Type} [Fintype I] (M : Matrix I (Coord n S) ℂ)
    (hb : ∀ w, (∑ i, ‖(M *ᵥ w) i‖^2) ≤ dualSquare w) :
    ∃ B : Matrix (Coord n S) (Coord n S) ℂ, ∀ w,
      (∑ i, ‖(B *ᵥ w) i‖^2) + (∑ i, ‖(M *ᵥ w) i‖^2) = dualSquare w := by
  let D : Matrix (Coord n S) (Coord n S) ℂ := Matrix.diagonal fun i => (coordWeight i:ℂ)
  have hD : D.IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (by
      unfold IsSelfAdjoint
      funext i
      simp)
  have hp : (D - Mᴴ * M).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr
      ⟨hD.sub (posSemidef_conjTranspose_mul_self M).1,fun w => ?_⟩
    rw [sub_mulVec, dotProduct_sub, gram_eval, show star w ⬝ᵥ D *ᵥ w = _ from diag_eval w,
      ← Complex.ofReal_sub, Complex.nonneg_iff]
    exact ⟨sub_nonneg.mpr (hb w), rfl⟩
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  change D - Mᴴ * M = Bᴴ * B at hB
  refine ⟨B,fun w => Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_add, ← gram_eval, ← gram_eval, ← hB, sub_mulVec, dotProduct_sub,
    sub_add_cancel]
  exact diag_eval w

def remainderAt (σ : F →+* ℂ) (D : Coord n S → Coord n S → ℂ) : Prop :=
  ∀ w : Coord n S → ℂ,
    (∑ i, ‖∑ j, D i j * w j‖^2) +
      (∑ i ∈ d.positiveMass, d.Λ⁻¹^2 * ‖evalRow d.rows σ.toRatAlgHom w i‖^2) =
      dualSquare w

theorem factor_at (σ : F →+* ℂ) : ∃ D, remainderAt d σ D := by
  let M : Matrix {i // i ∈ d.positiveMass} (Coord n S) ℂ :=
    Matrix.of fun i j => (d.Λ⁻¹:ℝ) * euclideanRow (d.rows.packetRows i.val) σ.toRatAlgHom j
  have eq (w : Coord n S → ℂ) :
      (∑ i, ‖(M *ᵥ w) i‖^2) =
      ∑ i ∈ d.positiveMass, d.Λ⁻¹^2 * ‖evalRow d.rows σ.toRatAlgHom w i‖^2 := by
    rw [Finset.sum_subtype d.positiveMass (fun _ => Iff.rfl)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖∑ j, ((d.Λ⁻¹:ℝ):ℂ) * euclideanRow _ _ j * w j‖^2 = _
    simp only [evalRow, mul_assoc, ← mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hb := d.positive_bound _ (weighted_of_operator d.rows d.bound)
  obtain ⟨B,hB⟩ := gram_completion M fun w => (eq w).trans_le (hb.2.2 σ.toRatAlgHom w)
  exact ⟨fun i j => B i j, fun w => by rw [← eq]; exact hB w⟩

end
end Erdos366.GraphFit

#print axioms Erdos366.GraphFit.gram_completion
#print axioms Erdos366.GraphFit.factor_at
