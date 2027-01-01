import VolFactor
import VolTarget

/-! Normalize columns at an embedding by their prescribed
Gram–Schmidt lengths. This absorbs the entire reference volume. -/
namespace Global366.SlotEnergy.Component.Volume
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {I K : Type} [Fintype I] [Field K]

def ln (X : Matrix I I ℂ) := Real.log ‖X.det‖
def normalized [NumberField K] (τ : K →ₐ[ℚ] ℂ) (M : Matrix I I K) (p : I → ℝ) :=
  τ.mapMatrix M * Matrix.diagonal (fun i => (Real.exp (p i) : ℂ))

theorem scaled_log [NumberField K] (τ : K →ₐ[ℚ] ℂ) (M : Matrix I I K) (p : I → ℝ)
    (h : M.det ≠ 0) :
    ln (normalized τ M p) = Real.log ‖τ M.det‖ + ∑ i, p i := by
  have hτ : 0 < ‖τ M.det‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr h)
  unfold ln normalized
  rw [Matrix.det_mul,← AlgHom.map_det,Matrix.det_diagonal,norm_mul,norm_prod]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [← Real.exp_sum, Real.log_mul hτ.ne' (Real.exp_pos _).ne',Real.log_exp]

theorem zero_log {A : Matrix I I ℂ} (h : Built A) : ln A = 0 := by
  rw [ln,h.norm_det,Real.log_one]

end
end Global366.SlotEnergy.Component.Volume
#print axioms Global366.SlotEnergy.Component.Volume.scaled_log
#print axioms Global366.SlotEnergy.Component.Volume.zero_log
