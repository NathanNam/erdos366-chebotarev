import CB77Installed
namespace Erdos366.RegisterGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
open Erdos366.Frob Erdos366.Tile Erdos366.Raise

open Erdos366.First Erdos366.Product Erdos366.Scale
open scoped NumberField


open Erdos366.DriftGate Erdos366.Gate
open Erdos366.QuotientTerm Erdos366.RingGate Erdos366.Fork107
variable {Z : ScaledModel v κ} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {ι : E →+* ℂ_[v.resPrime]} {σ : E ≃ₐ[ℚ] E} {n L m J d : ℕ}
open Erdos366.CoordinateGate
open Erdos366.MarkerGate

variable {c a b ε H U : ℝ}

/-- The seed-adjusted capacity of a single scalar marker. The dyadic
factor c disappears. The two endpoint enlargements both contribute. -/
theorem window_price (Z : ScaledModel v κ) (B : Sector) (hc : 0 < c)
    (ha : 0 < a) (hab : a ≤ b) (he : 0 ≤ ε) (ht : 0 ≤ H) :
    (Z.win B .id 0 (rise 0 H (physical c a b ε))).defect (Probe.tap 0) =
      Asymptotic.const Z.U (B.mass * H * (Real.log (b/a) + 2*ε)) := by
  have hb := ha.trans_le hab
  have lo : 0 < c*a*Real.exp (-ε) := by positivity
  have le : c*a*Real.exp (-ε) ≤ c*b*Real.exp ε := by
    have : Real.exp (-ε) ≤ Real.exp ε := Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hab hc.le) this
      (Real.exp_pos _).le (mul_nonneg hc.le hb.le)
  have band : IsBand (physical c a b ε) := isBand_Icc lo _
  have win := band.window_rise 0 H
  rw [Probe.defect_tap_right (Z.tap_le_win_zero win.toRadial),← up_zero,
    Z.win_cap win,integral_rise band.measurable,Shape.card_id,Nat.cast_one,
    one_mul,max_eq_right ht,sub_zero,physical,logHaar_real_Icc lo le]
  rw [Real.log_mul (by positivity : c*b ≠ 0) (Real.exp_pos ε).ne',
    Real.log_mul (by positivity : c*a ≠ 0) (Real.exp_pos (-ε)).ne',
    Real.log_exp,Real.log_exp,Real.log_mul hc.ne' hb.ne',Real.log_mul hc.ne' ha.ne',
    Real.log_div hb.ne' ha.ne']
  congr 1
  ring

/-- A request may use any lower top on this same physical interval. -/
theorem lower_window (Z : ScaledModel v κ) (B : Sector)
    (hc : 0 < c) (ha : 0 < a) (h : U ≤ H) :
    Z.win B .id 0 (rise 0 U (physical c a b ε)) ≤
      Z.win B .id 0 (rise 0 H (physical c a b ε)) := by
  have band : IsBand (physical c a b ε) :=
    isBand_Icc (by positivity : 0 < c*a*Real.exp (-ε)) _
  refine Z.win_mono (band.window_rise _ _).toRadial (band.window_rise _ _).toRadial ?_
  intro r _
  by_cases e : r ∈ physical c a b ε
  · rw [rise_of_mem _ _ e,rise_of_mem _ _ e]
    exact max_le_max le_rfl h
  · rw [rise_of_notMem _ _ e,rise_of_notMem _ _ e]

end
end Erdos366.RegisterGate
