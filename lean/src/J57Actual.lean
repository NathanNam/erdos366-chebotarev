import J57Link
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

open scoped MatrixOrder ComplexOrder
variable [Fintype ι] (ρ : ι → ℝ) (T : Matrix n n ℂ)

omit [Fintype ι] in
theorem act_true (U L C B Λ V : Matrix n n ℂ) (v s a : n → ℂ) (hV : V = diagonal v) :
    act ⟨transmission U L C B Λ V,direct U C B Λ,conjugate U B Λ⟩ v 0 s a (star a) =
    a + (U * Λ * L - U * Λ * (B * C) * Λ * L) *ᵥ s +
      (-(U * Λ * B * C * U⁻¹)) *ᵥ a + (U * Λ * B * (U⁻¹).map star) *ᵥ star a := by
  rw [hV,act,sub_zero,one_smul]
  simp only [transmission, direct, conjugate,sub_mulVec]
  abel

/-- The ideal coefficients act on the vectors of the original
tail-first recursion, in the coordinates of Spectral 4357. -/
theorem exact_chain {bs : List (Link ι n)} (ha : Aligned ρ T bs)
    {z : ι → ℂ} (hz : z ∈ disk ρ) (a : ℕ → n → ℂ) (u : n → ℂ) :
    ideal ρ T z a u bs =
      (inlet T bs)⁻¹ *ᵥ (run (T *ᵥ u) z (circuit ρ a bs)).W := by
  induction bs with
  | nil =>
    have ht : IsUnit T.det := ha
    simp only [inlet,ideal,circuit,run,mulVec_mulVec,nonsing_inv_mul _ ht,one_mulVec]
  | cons b bs ih =>
    obtain ⟨_,_,hal⟩ := ha
    have hu := inlet_unit ρ T hal
    have hd := rows_ok ρ _ (circuit_rows ρ a bs) hz
    have ht := transfer_run b.gp b.ks b.pd b.gu b.gl (a bs.length)
      (rotateRow ρ b.e) z (inlet T bs) hu (T *ᵥ u) (circuit ρ a bs) hd (row_disk ρ b.e hz)
    dsimp only at ht
    rw [same_run (T *ᵥ u) 0 z (circuit_same ρ a bs)] at ht
    rw [ideal,ih hal,inlet,circuit,ht]
    unfold exactCoeff
    exact act_true _ _ _ _ _ _ _ _ _ rfl
end
end Erdos366.Chain
