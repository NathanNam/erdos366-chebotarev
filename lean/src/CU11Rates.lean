import CU11Factor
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

/-- A uniform envelope allowing polynomial growth in log height
and even polynomial shrinkage of the nominal log lengths. -/
def budgetConstant (e : ℝ) : ℝ :=
  e * (3 + |Real.eulerMascheroniConstant| + Real.log 2)

theorem limit_bound {a e : ℝ} (ha : 1 ≤ a) (he : 0 ≤ e) :
    e * limit a (1/a) ≤ budgetConstant e * a := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have l := Real.log_le_sub_one_of_pos (show 0 < 1 + a by positivity)
  have ht := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have hg := abs_nonneg Real.eulerMascheroniConstant
  unfold limit shape budgetConstant
  rw [one_div_one_div, mul_assoc e]
  apply mul_le_mul_of_nonneg_left _ he
  nlinarith only [ha,l,ht,hg]

/-- The rate estimate is independent of the arithmetic input,
packet count, marker lists and all the observation spaces. -/
def Rates (e A : ℝ) (n s G : ℕ) : Prop :=
  2 ≤ (G:ℝ) ∧
  ∀ U η ε : ℝ, U^2 * (η+2*ε) ≤ 1 / (G:ℝ)^(A+301) →
    (loss G n (A+1) U η ε + (G:ℝ)^(-(A+1))/2) +
      e * limit ((G:ℝ)^s) (1/(G:ℝ)^s) * (G:ℝ)^(2*n) * Real.exp (-(G:ℝ)/2)
    ≤ 4 / (G:ℝ)^A

theorem rates_eventually (e A : ℝ) (n s : ℕ) (he : 0 ≤ e) :
    ∀ᶠ G : ℕ in atTop, Rates e A n s G := by
  filter_upwards [loss_rate A n, Erdos366.RestoreGate.fast (A+1) (s+n+1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (budgetConstant e)),
    eventually_ge_atTop (2:ℕ)] with G hl hf hk hg
  have ht : (2:ℝ) ≤ G := by exact_mod_cast hg
  have h1 : (1:ℝ) ≤ G := by linarith
  have hp : (0:ℝ) < G := by linarith
  refine ⟨ht,?_⟩
  intro U η ε h
  have h₁ : e * limit ((G:ℝ)^s) (1/(G:ℝ)^s) * (G:ℝ)^(2*n) *
      Real.exp (-(G:ℝ)/2) ≤ 1 / (G:ℝ)^(A+1) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hf
    calc
      _ ≤ ((G:ℝ) * (G:ℝ)^s) * (G:ℝ)^(2*n) :=
        mul_le_mul_of_nonneg_right
          ((limit_bound (one_le_pow₀ h1) he).trans (mul_le_mul_of_nonneg_right hk
            (by positivity))) (by positivity)
      _ = (G:ℝ)^(1+s+2*n) := by rw [pow_add,pow_add,pow_one]
      _ ≤ (G:ℝ)^(4*(s+n+1)) := pow_le_pow_right₀ h1 (by omega)
  have h₂ : 2 * (1 / (G:ℝ)^(A+1)) ≤ 1 / (G:ℝ)^A := by
    rw [Real.rpow_add_one hp.ne' A,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [ht,Real.rpow_pos_of_pos hp A]
  rw [Real.rpow_neg hp.le,← one_div]
  have hn : 0 ≤ 1 / (G:ℝ)^(A+1) := by positivity
  linarith only [h₁,h₂,hn,hl (A+1) U η ε le_rfl h]

end
end Erdos366.MarkerFee
