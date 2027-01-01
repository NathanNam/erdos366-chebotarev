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

/-- A uniform upper bound in the library's low/high convention. -/
def shape (w : ℝ) : ℝ :=
  1 + (|Real.eulerMascheroniConstant| + Real.log (1 + 1 / w)) / 2

def limit (H w : ℝ) : ℝ := shape w + (H + Real.log 2)

theorem limit_nonneg {H w : ℝ} (hH : 0 ≤ H) (hw : 0 < w) : 0 ≤ limit H w := by
  have hl := Real.log_nonneg (show 1 ≤ 1 + 1 / w by
    exact le_add_of_nonneg_right (by positivity))
  have ht := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  unfold limit shape
  positivity

/-- The bound on -z log z/(1-z) remains valid as z approaches one. -/
theorem ratio_term {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    -(z * Real.log z / (1-z)) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at h
  have h' := mul_le_mul_of_nonneg_left h hz.le
  rw [mul_sub,mul_inv_cancel₀ hz.ne'] at h'
  rw [← neg_div,div_le_iff₀ (sub_pos.mpr hz')]
  linarith only [h']

theorem shape_bound {z w : ℝ} (hz : 0 < z) (hw : 0 < w)
    (h : z * (1 + w) ≤ 1) : WindowPrice.psi z ≤ shape w := by
  have hz' : z < 1 := by nlinarith only [hz,hw,h]
  have hx : (1-z)⁻¹ ≤ 1 + 1 / w := by
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hz')]
    field_simp
    nlinarith only [h]
  have hl := Real.log_le_log (inv_pos.mpr (sub_pos.mpr hz')) hx
  rw [Real.log_inv] at hl
  unfold WindowPrice.psi shape
  linarith only [hl,ratio_term hz hz', neg_le_abs Real.eulerMascheroniConstant]

/-- Enlarging the ends only decreases the low/high ratio. -/
theorem ratio_bound {lo hi c ε w : ℝ} (hc : 0 < c) (he : 0 ≤ ε)
    (hl : 0 < lo) (hh : 0 < hi) (len : w ≤ Real.log (hi/lo)) :
    (c*lo*Real.exp (-ε) / (c*hi*Real.exp ε)) * (1+w) ≤ 1 := by
  have lower := len.trans (Real.log_le_sub_one_of_pos (div_pos hh hl))
  have h : lo*(1+w) ≤ hi := by
    have := (le_div_iff₀ hl).mp (show 1+w ≤ hi/lo by linarith)
    rwa [mul_comm]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  calc
    _ = c*(lo*(1+w))*Real.exp (-ε) := by ring
    _ ≤ c*hi*Real.exp ε := mul_le_mul (mul_le_mul_of_nonneg_left h hc.le)
      (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)

end
end Erdos366.MarkerFee
