import J57Actual
import J57Iterate
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

open scoped MatrixOrder ComplexOrder
variable [Fintype ι] (ρ : ι → ℝ) (T : Matrix n n ℂ)


theorem tolerance {K ε : ℝ} (hk : 0 ≤ K) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ K * (δ + δ) < ε := by
  let δ := min 1 (ε / (2 * (K+1)))
  have h : 0 < δ := by unfold δ; positivity
  have h' : δ * (2 * (K+1)) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 2*(K+1))).mp (min_le_right _ _)
  exact ⟨δ,h,min_le_left _ _,by nlinarith⟩

theorem disk_small {δ : ℝ} (h : 0 < δ) {M : ℝ} (hM : -Real.log δ ≤ M)
    {D : ℂ} (hd : ‖D‖ ≤ Real.exp (-M)) : ‖D‖ ≤ δ :=
  hd.trans ((Real.exp_le_exp.mpr (neg_le.mp hM)).trans_eq (Real.exp_log h))

/-- One common program, chosen before the phases, the inputs and the
gate, approximates the original factored run uniformly in all entries. -/
theorem uniform_run (σ : R →+* ℂ) (hd : DenseRange σ) {bs : List (Link ι n)}
    (ha : Aligned ρ T bs) {H ε : ℝ} (hh : 0 ≤ H) (he : 0 < ε) :
    ∃ (δ : ℝ) (ps : Program ι n R), 0 < δ ∧ δ ≤ 1 ∧ Prepared ρ T σ δ bs ps ∧
      ∀ z ∈ disk ρ, ∀ D : ℂ, ‖D‖ ≤ δ → ∀ a u, Inputs H a u bs.length →
      ∀ i, ‖output σ z D a (star a) u ps i -
        ((inlet T bs)⁻¹ *ᵥ (run (T *ᵥ u) z (circuit ρ a bs)).W) i‖ < ε := by
  obtain ⟨K,hK,h⟩ := chain_control ρ T bs hh
  obtain ⟨δ,hδ,h1,hk⟩ := tolerance hK he
  obtain ⟨ps,hps⟩ := prepare ρ T σ hd ha hδ
  refine ⟨δ,ps,hδ,h1,hps,?_⟩
  intro z hz D hD a u hin i
  rw [← exact_chain ρ T ha hz a u]
  have h' := h σ δ hδ.le h1 ps hps z hz D (hD.trans h1) a u hin i
  exact h'.trans_lt ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hD) hK).trans_lt hk)
end
end Erdos366.Chain
