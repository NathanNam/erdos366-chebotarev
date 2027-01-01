import CT11Apply
namespace Erdos366.MarkerFee
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
open scoped Classical BigOperators
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Tensor
open Module Erdos366.FixedTaps WindowPrice
open Erdos366.BillIdentity Erdos366.PacketFamily
open Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.LeafScale
open Erdos366.ShadowGate Erdos366.RestoreGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

/-- The normalizer cancels exactly. We need only the lower bound
on the place weight, including at the selected split place. -/
theorem cancel_units {G n : ℕ} {ξ M w N e R F : ℝ}
    (hM : 0 < M) (hξ : ξ = M * Real.exp ((G:ℝ)/2)) (hw : 0 < w)
    (he : w⁻¹ ≤ e) (hN : 0 < N) (hR : 0 ≤ R)
    (hF : F ≤ N * (G:ℝ)^(2*n) * (1/(M * Real.exp G)) * R) :
    ξ * (F / w) / N ≤ e * R * (G:ℝ)^(2*n) * Real.exp (-(G:ℝ)/2) := by
  have hξ' : 0 < ξ := hξ.symm ▸ mul_pos hM (Real.exp_pos _)
  have hratio : ξ * (1/(M * Real.exp G)) = Real.exp (-(G:ℝ)/2) := by
    rw [hξ,show -(G:ℝ)/2 = (G:ℝ)/2-G by ring,Real.exp_sub]
    field_simp
  calc
    _ ≤ ξ * ((N * (G:ℝ)^(2*n) * (1/(M * Real.exp G)) * R) / w) / N :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hF hw.le) hξ'.le) hN.le
    _ = w⁻¹ * R * (G:ℝ)^(2*n) * Real.exp (-(G:ℝ)/2) := by
      rw [← hratio,div_eq_mul_inv _ w]
      field_simp
    _ ≤ _ := by gcongr

theorem weight_inverse {E : Type} [Field E] [NumberField E] (v : FinPlace E) :
    v.place.weight⁻¹ ≤ (finrank ℚ E:ℝ) := by
  have hd : (0:ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos (R := ℚ) (M := E)
  simpa only [one_div,inv_inv] using
    one_div_le_one_div_of_le (inv_pos.mpr hd) (Place.inv_finrank_le_weight v.place)

end
end Erdos366.MarkerFee
