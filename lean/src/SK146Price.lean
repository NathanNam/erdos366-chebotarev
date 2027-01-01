import SK146Quotient

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Calibration
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8000

variable {E : Type} [Field E] {m r s : ℕ} (C : Type)

variable [NumberField E] [Fintype C] [NeZero m] [NeZero r]
  {ι : Type} {u : Ultrafilter ι} (L : Series u) (I : Sector)

open Real

/-- Capacity of the reduced tuple above the unchanged common floor. -/
theorem portCap (h : r ∣ m) {d H : ℝ} (hh : d ≤ H) :
    (prefixPort (E := E) C L I h d H).cap (up d) =
      Asymptotic.const u (I.mass * (Fintype.card C * (Module.finrank ℚ E : ℝ) *
        log r * (H - d))) := by
  unfold prefixPort
  rw [Probe.cap_pull_of_surjective _ _ (Probe.tap_mono (by simp [hh]))
    (.of_forall fun _ => tupleDown_surj C h)]
  rw [Probe.cap,Probe.len_tap,Probe.len_tap,Asymptotic.mk_const,Asymptotic.mk_const,
    ← map_sub,Nat.card_fun,ModO.card,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,
    Sector.dot_up,Sector.dot_up,Nat.card_eq_fintype_card]
  congr 1
  ring

/-- Relative lengths can be compared because both pulls live
on the same quotient and have the same floor. -/
theorem portDifference [NeZero s] (h : r ∣ m) (g : s ∣ m) {d H : ℝ} (hh : d ≤ H) :
    (prefixPort (E := E) C L I g d H).len - (prefixPort (E := E) C L I h d H).len =
      Asymptotic.const u (I.mass * (Fintype.card C * (Module.finrank ℚ E : ℝ) *
        log ((s:ℝ) / r) * (H - d))) := by
  have he : (prefixPort (E := E) C L I g d H).len - (prefixPort (E := E) C L I h d H).len =
      (prefixPort (E := E) C L I g d H).cap (up d) -
        (prefixPort (E := E) C L I h d H).cap (up d) := by
    rw [Probe.cap,Probe.cap,sub_sub_sub_cancel_right]
  rw [he,portCap (E := E) C L I g hh,portCap (E := E) C L I h hh,← map_sub,
    log_div (by exact_mod_cast NeZero.ne s) (by exact_mod_cast NeZero.ne r)]
  congr 1
  ring

end
end Erdos366.Skeleton.Neutral
