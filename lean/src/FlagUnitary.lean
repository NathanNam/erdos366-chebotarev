import FitEnd
import GramAdjoint

/-! Invariance of the binomial column form under the adapted frame. -/
namespace Erdos366.GraphFit
open Global366.SymStep Global366.SlotEnergy Global366.GainLink
open Global366.SlotEnergy.Component.Splice.Cross
open Finset Matrix
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

private theorem column_adjoint {n : ℕ} (a b c d : ℂ) (x y : Fin (n+1) → ℂ) :
    (∑ i : Fin (n+1), (n.choose i.val:ℂ) * conj ((powerMatrix n a b c d *ᵥ x) i) * y i) =
    ∑ i : Fin (n+1), (n.choose i.val:ℂ) * conj (x i) *
      ((powerMatrix n (conj a) (conj c) (conj b) (conj d) *ᵥ y) i) := by
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_assoc (n.choose j.val:ℂ), adjoint_weight]
  ring

private theorem reverse_adapted {a b c d z u₁ u₂ v₁ v₂ : ℂ} {L : ℝ}
    (h : Adapted a b c d L z u₁ u₂ v₁ v₂) (n : ℕ) :
    powerMatrix n (conj u₁) (conj v₁) (conj u₂) (conj v₂) * powerMatrix n u₁ u₂ v₁ v₂ =
      1 := by
  have h₁ : conj u₁*u₁ + conj u₂*u₂ = 1 := by
    have hx : ‖u₁‖^2 + ‖u₂‖^2 = 1 := by
      rw [← Real.sq_sqrt (show 0 ≤ ‖u₁‖^2 + ‖u₂‖^2 by positivity),← twoNorm,
        h.first_unit, one_pow]
    rw [Complex.conj_mul', Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_add,hx,Complex.ofReal_one]
  have hu : conj u₁ = v₂ := by
    linear_combination v₂*h₁ - u₂*h.orthogonal - conj u₁*h.det
  have hv : conj u₂ = -v₁ := by
    linear_combination -v₁*h₁ + u₁*h.orthogonal - conj u₂*h.det
  have hu' : conj v₂ = u₁ := by rw [← hu,starRingEnd_self_apply]
  have hv' : conj v₁ = -u₂ := by rw [← neg_eq_iff_eq_neg.mpr hv,map_neg,starRingEnd_self_apply]
  rw [powerMatrix_mul,hu,hv,hu',hv',show v₂*u₁ + -u₂*v₁ = 1 by linear_combination h.det,
    show v₂*u₂ + -u₂*v₂ = 0 by ring, show -v₁*u₁ + u₁*v₁ = 0 by ring,
    show -v₁*u₂ + u₁*v₂ = 1 by linear_combination h.det]
  ext i j
  simp [powerMatrix,entry_one,Matrix.one_apply,Fin.ext_iff]

theorem adapted_unitary {n : ℕ} {S : Type} [Fintype S] {a b c d z u₁ u₂ v₁ v₂ : ℂ} {L : ℝ}
    (h : Adapted a b c d L z u₁ u₂ v₁ v₂) (w : Coord n S → ℂ) :
    dualSquare (symCol u₁ u₂ v₁ v₂ w) = dualSquare w := by
  let x : Fin (n+1) → ℂ := fun j => w (.inl j)
  have hq := column_adjoint u₁ u₂ v₁ v₂ x (powerMatrix n u₁ u₂ v₁ v₂ *ᵥ x)
  rw [mulVec_mulVec, reverse_adapted h, one_mulVec] at hq
  unfold dualSquare
  refine congrArg (· + ∑ s : S, ‖w (.inr s)‖^2) ?_
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.conj_mul',← mul_assoc]
  exact hq

end
end Erdos366.GraphFit
#print axioms Erdos366.GraphFit.adapted_unitary
