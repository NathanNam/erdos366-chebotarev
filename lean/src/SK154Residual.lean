import SK149End
import FitComplete

/-! Residual Gram forms for arbitrary admissible weights at the active rows.
The conjugate embeddings share one choice of factor. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000

open Erdos366.GraphFit Matrix
open scoped ComplexConjugate

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)
  (t : (E →ₐ[ℚ] ℂ) → P → ℝ)

def weightedRemainder (σ : E →+* ℂ) (D : Coord n S → Coord n S → ℂ) : Prop :=
  ∀ w : Coord n S → ℂ, (∑ i, ‖∑ j, D i j * w j‖^2) +
    (∑ i ∈ d.positiveMass, (t σ.toRatAlgHom i)^2 * ‖evalRow d.rows σ.toRatAlgHom w i‖^2) =
    dualSquare w

theorem weightedFactor (ht : d.positiveBound t) (σ : E →+* ℂ) :
    ∃ D, weightedRemainder d t σ D := by
  let M : Matrix ↥d.positiveMass (Coord n S) ℂ :=
    Matrix.of fun i j => (t σ.toRatAlgHom i.val : ℂ) *
      euclideanRow (d.rows.packetRows i.val) σ.toRatAlgHom j
  have eq (w : Coord n S → ℂ) :
      (∑ i, ‖(M *ᵥ w) i‖^2) =
      ∑ i ∈ d.positiveMass, (t σ.toRatAlgHom i)^2 * ‖evalRow d.rows σ.toRatAlgHom w i‖^2 := by
    rw [Finset.sum_subtype d.positiveMass (fun _ => Iff.rfl)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖∑ j, (t σ.toRatAlgHom i.val:ℂ) * euclideanRow _ _ j * w j‖^2 = _
    simp only [evalRow,mul_assoc,← mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs]
  obtain ⟨B,hB⟩ := gram_completion M fun w => (eq w).trans_le (ht.2.2 σ.toRatAlgHom w)
  exact ⟨fun i j => B i j, fun w => by rw [← eq]; exact hB w⟩

def weightedRaw (σ : E →+* ℂ) (D : Coord n S → Coord n S → ℂ) : Prop :=
  ∀ w : Coord n S → ℂ, (∑ i, ‖∑ j, D i j * w j‖^2) +
    (∑ i ∈ d.positiveMass, (t σ.toRatAlgHom i)^2 *
      ‖∑ j, σ (d.rows.packetRows i j) * w j‖^2) = dualSquare (unhexCol w)

theorem weightedFactorRaw (ht : d.positiveBound t) (σ : E →+* ℂ) :
    ∃ D, weightedRaw d t σ D := by
  obtain ⟨D,hD⟩ := weightedFactor d t ht σ
  let B (i j : Coord n S) := ∑ k, D i k * unhexRows k j
  refine ⟨B,fun w => ?_⟩
  have h := hD (unhexCol w)
  have eq (i : Coord n S) : (∑ j, B i j * w j) = ∑ k, D i k * unhexCol w k := by
    simp only [B,unhex_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  simp_rw [eq]
  simp_rw [← eval_hex, hex_unhex] at h
  exact h

theorem residualConjDot {I : Type} [Fintype I] (f w : I → ℂ) :
    ‖∑ j, conj (f j) * w j‖ = ‖∑ j, f j * conj (w j)‖ := by
  rw [← Complex.norm_conj (∑ j, f j * conj (w j))]
  simp only [map_sum,map_mul,starRingEnd_self_apply]

theorem weightedRawConj (ht : d.positiveBound t) (σ : E →+* ℂ)
    (D : Coord n S → Coord n S → ℂ) (hD : weightedRaw d t σ D) :
    weightedRaw d t (star σ) (fun i j => conj (D i j)) := by
  intro w
  have eq (a : E) : star σ a = conj (σ a) := rfl
  have dual : dualSquare (unhexCol (fun j => conj (w j))) = dualSquare (unhexCol w) := by
    simp only [dualSquare,← conj_unhexCol,Complex.norm_conj]
  refine Eq.trans ?_ ((hD (fun j => conj (w j))).trans dual)
  simp_rw [eq,residualConjDot]
  apply congrArg (_ + ·)
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ht.2.1 σ.toRatAlgHom (star σ).toRatAlgHom (fun _ => rfl) i hi]

theorem weightedResidual (ht : d.positiveBound t) (hi : Imaginary E) :
    ∃ A : Residual E n S, Compatible A ∧
      ∀ (τ : E →ₐ[ℚ] ℂ) (w : Coord n S → ℂ),
        (∑ i, ‖∑ j, A i j τ.toRingHom * w j‖^2) +
          (∑ i ∈ d.positiveMass, (t τ i)^2 * ‖∑ j, τ (d.rows.packetRows i j) * w j‖^2) =
            dualSquare (unhexCol w) := by
  choose B hB using weightedFactorRaw d t ht
  let _ : LinearOrder (E →+* ℂ) := linearOrderOfSTO WellOrderingRel
  have ne (σ : E →+* ℂ) : star σ ≠ σ :=
    fun h => hi σ (ComplexEmbedding.isReal_iff.mpr h)
  let U : Residual E n S := fun i j σ =>
    if σ < star σ then B σ i j else conj (B (star σ) i j)
  refine ⟨U,?_,?_⟩
  · intro i j σ
    dsimp only [U]
    rcases (ne σ).lt_or_gt with h|h
    · simp [h,not_lt.mpr h.le]
    · simp [h,not_lt.mpr h.le]
  · have all (σ : E →+* ℂ) : weightedRaw d t σ (fun i j => U i j σ) := by
      by_cases h : σ < star σ
      · simpa [U,h] using hB σ
      · simpa [U,h] using weightedRawConj d t ht (star σ) (B (star σ)) (hB (star σ))
    exact fun τ => all τ.toRingHom

end
end Erdos366.Skeleton.Neutral

#print axioms Erdos366.Skeleton.Neutral.weightedResidual
