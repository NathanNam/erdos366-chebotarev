import FitGram
import FitHex

/-! Solve the residual problem simultaneously at conjugate embeddings. -/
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


def Raw (σ : F →+* ℂ) (D : Coord n S → Coord n S → ℂ) : Prop :=
  ∀ w : Coord n S → ℂ,
    (∑ i, ‖∑ j, D i j * w j‖^2) +
      (∑ i ∈ d.positiveMass, d.Λ⁻¹^2 * ‖∑ j, σ (d.rows.packetRows i j) * w j‖^2) =
    dualSquare (unhexCol w)

theorem factor_raw (σ : F →+* ℂ) : ∃ D, Raw d σ D := by
  obtain ⟨D,hD⟩ := factor_at d σ
  let B (i j : Coord n S) := ∑ k, D i k * unhexRows k j
  refine ⟨B,fun w => ?_⟩
  have h := hD (unhexCol w)
  have eq (i : Coord n S) : (∑ j, B i j * w j) = ∑ k, D i k * unhexCol w k := by
    simp only [B,unhex_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  simp_rw [eq]
  simp_rw [← eval_hex, hex_unhex] at h
  exact h

private theorem dual_conj (w : Coord n S → ℂ) :
    dualSquare (unhexCol (fun j => conj (w j))) = dualSquare (unhexCol w) := by
  simp only [dualSquare, ← conj_unhexCol, Complex.norm_conj]

private theorem conj_dot {I : Type} [Fintype I] (f w : I → ℂ) :
    ‖∑ j, conj (f j) * w j‖ = ‖∑ j, f j * conj (w j)‖ := by
  rw [← Complex.norm_conj (∑ j, f j * conj (w j))]
  simp only [map_sum, map_mul, starRingEnd_self_apply]

theorem raw_conj (σ : F →+* ℂ) (D : Coord n S → Coord n S → ℂ)
    (hD : Raw d σ D) : Raw d (star σ) (fun i j => conj (D i j)) := by
  intro w
  have eq (a : F) : star σ a = conj (σ a) := rfl
  simp_rw [eq, conj_dot]
  exact (hD _).trans (dual_conj w)

theorem residual_exists (hi : Imaginary F) :
    ∃ A : Residual F n S, Compatible A ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∀ w,
      limitSq d A τ w = dualSquare (unhexCol w) := by
  choose B hB using factor_raw d
  let _ : LinearOrder (F →+* ℂ) := linearOrderOfSTO WellOrderingRel
  have ne (σ : F →+* ℂ) : star σ ≠ σ :=
    fun h => hi σ (ComplexEmbedding.isReal_iff.mpr h)
  let U : Residual F n S := fun i j σ =>
    if σ < star σ then B σ i j else conj (B (star σ) i j)
  refine ⟨U,?_,?_⟩
  · intro i j σ
    dsimp only [U]
    rcases (ne σ).lt_or_gt with h|h
    · simp [h,not_lt.mpr h.le]
    · simp [h,not_lt.mpr h.le]
  · have all (σ : F →+* ℂ) : Raw d σ (fun i j => U i j σ) := by
      by_cases h : σ < star σ
      · simpa [U,h] using hB σ
      · simpa [U,h] using raw_conj d (star σ) (B (star σ)) (hB (star σ))
    exact fun τ => all τ.toRingHom

/-- Simultaneous approximation of the desired metric by genuine integral
paddings. Columns may move with the dilation. -/
def ColumnLimit (G : ℕ → Padding d) : Prop :=
  ∀ τ : F →ₐ[ℚ] ℂ, ∀ (w : ℕ → Coord n S → ℂ) (v : Coord n S → ℂ),
    (∀ j, Tendsto (fun t => w t j) atTop (𝓝 (v j))) →
    Tendsto (fun t : ℕ => graphSq d (G t) τ (fun j => (t:ℂ)⁻¹ * w t j))
      atTop (𝓝 (dualSquare (unhexCol v)))

theorem metric_realization (hi : Imaginary F) :
    ∃ (A : Residual F n S) (G : ℕ → Padding d), Compatible A ∧
      RealizesScale d A G ∧ ColumnLimit d G := by
  obtain ⟨A,ha,hq⟩ := residual_exists d hi
  obtain ⟨G,hg⟩ := integral_padding d A ha
  refine ⟨A,G,ha,hg,fun τ w v hw => ?_⟩
  rw [← hq τ v]
  exact graph_limit d hg τ w v hw

end
end Erdos366.GraphFit

#print axioms Erdos366.GraphFit.factor_raw
#print axioms Erdos366.GraphFit.raw_conj
#print axioms Erdos366.GraphFit.residual_exists
#print axioms Erdos366.GraphFit.metric_realization
