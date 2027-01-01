import CY11Rates

namespace Erdos366.UniformStep
open Erdos366.DigitLifts Erdos366.SourceCost

noncomputable section
open Erdos366.PacketCosts
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Module Erdos366.LinearGate Erdos366.DigitPrice Erdos366.ReturnGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.ShadowHeight
open Erdos366.WidthRange Erdos366.RawPacket Erdos366.RingGate
set_option maxHeartbeats 10500000
set_option maxRecDepth 11500
open Erdos366.RawPacket Erdos366.ShadowField Erdos366.ShadowProduct
open Erdos366.RingGate Erdos366.ImageGate

open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate Erdos366.BillIdentity
open Erdos366.PacketFamily

open Erdos366.MarkerFee

open OAI.NumberTheory.Beal.Profile
open Erdos366.FreshGate (raw)
open scoped NumberField


variable {C : ℝ} {G : ℕ}

theorem poly_bound (hg : 1 ≤ (G:ℝ)) (hc : 0 ≤ C) (hcg : C ≤ G) (n : ℕ) :
    C * Real.log G ^ n ≤ (G:ℝ)^(n+1) := by
  rw [pow_succ,mul_comm]
  have hlog : Real.log G ≤ (G:ℝ) := by
    linarith only [Real.log_le_sub_one_of_pos (by linarith only [hg] : 0 < (G:ℝ))]
  exact mul_le_mul (pow_le_pow_left₀ (Real.log_nonneg hg) hlog n) hcg hc (by positivity)

theorem upper_length (hg : 4 ≤ (G:ℝ)) (hc : 0 ≤ C) (hcg : C ≤ G) (n : ℕ) :
    C * Real.log G ^ n + 2 * pad G ≤ (G:ℝ)^(n+2) := by
  have h : 1 ≤ (G:ℝ) := by linarith only [hg]
  have h₁ := poly_bound h hc hcg n
  have h₂ := one_le_pow₀ h (n := n+1)
  have h₃ : pad G ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  rw [pow_succ _ (n+1)]
  nlinarith only [h₁,h₂,h₃,mul_nonneg
    (sub_nonneg.mpr h₂) (sub_nonneg.mpr hg), hg]

theorem old_count (hg : 1 ≤ (G:ℝ)) (hcg : C ≤ G) (n : ℕ) :
    C * G ≤ (G:ℝ)^(n+2) := by
  rw [pow_add]
  have h₁ : C * G ≤ (G:ℝ)^2 := by rw [sq]; gcongr
  exact h₁.trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hg))

theorem lower_length (hg : 1 ≤ (G:ℝ)) (hc : 0 < C) (hcg : C ≤ G) (s : ℕ) :
    1 / (G:ℝ)^(s+1) ≤ 1 / C := by
  rw [pow_succ]
  exact one_div_le_one_div_of_le hc (hcg.trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hg)))

theorem height_bound (hcg : C ≤ G) (s : ℕ) : C * (G:ℝ)^s ≤ (G:ℝ)^(s+1) := by
  rw [pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left hcg (by positivity)

end
end Erdos366.UniformStep
