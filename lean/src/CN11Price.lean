import CM11Final
namespace Erdos366.RestoreGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.SplitDigits Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val

open Erdos366.RegisterGate Erdos366.MarkerGate Erdos366.FreshGate
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body

/-- The price difference, including clipping at the floor of a short marker. -/
theorem price (Z : ScaledModel v κ) (I : Sector) {c a b ε H d : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) (he : 0 ≤ ε) (hh : 0 ≤ H)
    (hd : 0 ≤ d) :
    (Z.win I .id 0 (rise 0 H (physical c a b ε))).defect
      (Z.win I .id 0 (rise 0 (max 0 (H-d)) (physical c a b ε))) =
    Asymptotic.const Z.U (I.mass * min H d * (Real.log (b/a) + 2*ε)) := by
  have lo := max_le hh (sub_le_self H hd)
  have le := lower_window (v := v) (ε := ε) (b := b) Z I hc ha lo
  have band : IsBand (physical c a b ε) := isBand_Icc (by positivity : 0 < c*a*Real.exp (-ε)) _
  have hu := window_price Z I hc ha hab he hh
  have hl := window_price Z I hc ha hab he (le_max_left 0 (H-d))
  rw [Probe.defect_of_ge (Z.tap_le_win_zero (band.window_rise 0 H).toRadial)] at hu
  rw [Probe.defect_of_ge (Z.tap_le_win_zero (band.window_rise 0 (max 0 (H-d))).toRadial)] at hl
  rw [Probe.defect_of_ge le,← sub_sub_sub_cancel_right _ _
    (Probe.tap 0 : Probe Z.series I Z.R).len, hu, hl, ← map_sub]
  congr 1
  rcases le_total H d with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
    ring

/-- A lowered window already supplied in a context bounds the cost of a higher one. -/
theorem upgrade {α : Type} {u : Ultrafilter α} {T : Series u}
    {P X : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {Δ : Ctx T P} {x : ∀ i, P i → X i} {H L : Probe T I X}
    (ty : Δ.Typed I x) (h : Δ.Supplies (raw L) x) :
    Δ.inc (raw H) x ≤ H.defect L := by
  have le := Ctx.inc_le_defect (P := raw H) ty h
  unfold raw at le
  rw [Internal.Probe.mk_rep (L := T) (I := I) (X := X) H,
      Internal.Probe.mk_rep (L := T) (I := I) (X := X) L] at le
  exact le

end
end Erdos366.RestoreGate
