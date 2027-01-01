import CX11Apply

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


/-- The two frequency allowances of the placement construction. -/
def pad (G : ℕ) := Real.exp (-(Real.log G)^2)
def grain (G : ℕ) := Real.exp (-(Real.log G)^3)

theorem pad_pos (G : ℕ) : 0 < pad G := Real.exp_pos _

theorem batch_pad (G : ℕ) : batch G = ⌈1 / pad G⌉₊ := by
  unfold pad Erdos366.LeafScale.batch
  rw [Real.exp_neg, one_div, inv_inv]

theorem grain_le {G : ℕ} (h : 1 ≤ Real.log G) : grain G ≤ pad G := by
  unfold grain pad
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (by rw [pow_succ _ 2]; exact le_mul_of_one_le_right (sq_nonneg _) h)

theorem log_large (B : ℝ) : ∀ᶠ G : ℕ in atTop, B ≤ Real.log G :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop B)

/-- Uniform in the packet and test parameters. Both the exact completion and
the short piece need only an upper estimate on the nominal sum. -/
theorem pad_budget {G : ℕ} {P : ℝ} (hg : 0 < (G:ℝ)) (h : 1 ≤ Real.log G)
    (hl : P+304 ≤ Real.log G) :
    (G:ℝ)^2 * (0+2*pad G) ≤ 1 / (G:ℝ)^(P+301) := by
  have b : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [zero_add, Real.rpow_def_of_pos hg, one_div, ← Real.exp_neg]
  have g : (G:ℝ)^2 = Real.exp (Real.log G + Real.log G) := by
    rw [Real.exp_add, Real.exp_log hg, sq]
  have two : (2:ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num : (0:ℝ) < 2)).symm
  unfold pad
  rw [g, two, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith only [b,h,mul_nonneg (show 0 ≤ Real.log G by linarith only [h])
    (show 0 ≤ Real.log G - (P+304) by linarith only [hl])]

end
end Erdos366.UniformStep
