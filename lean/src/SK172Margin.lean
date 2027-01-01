import SK171Mean
import OAI.NumberTheory.Beal.WindowPrice.Local

namespace Erdos366.Skeleton.Neutral
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice
open Erdos366.Skeleton.Calibration
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {E : Type} [Field E] [NumberField E]
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
  {Ω : Type} [Finite Ω] [Nonempty Ω] {A : Env Ω}
  (I : Sector) (x : Ω → 𝓞 E) (tx : A.Typed I x)

/-- At a fixed height the additional reading costs at most the
difference of the two window capacities, including both margins. -/
theorem markerMargin (B D : Band) (hBD : B ≤ D) (H : ℝ) (hH : 0 ≤ H) :
    ((Test.win (Win.marker I x tx) D H).read Z).UB
      ((Test.win (Win.marker I x tx) B H).read Z)
      (Asymptotic.const Z.U (I.mass * ((logSize D - logSize B) * H))) := by
  let w := Win.marker I x tx
  rw [Test.read_win, Test.read_win, Win.slope_one (w := w) rfl]
  refine (Probe.read_ub w.glob_typed _ _).weaken ?_
  rw [Band.lid_zero, Band.lid_zero, Probe.defect_of_ge, ← sub_sub_sub_cancel_right _ _
      (Probe.tap (up 0) : Probe Z.series w.cut.I Z.R).len,
    ← Probe.cap, ← Probe.cap, Z.view_cap_up, Z.view_cap_up, ← map_sub,
    max_eq_right hH, sub_zero, ← sub_mul, ← mul_sub, mul_assoc, Asymptotic.const_le]
  · exact le_of_eq (by rfl)
  apply Z.view_mono (B.window_up ..).toRadial (D.window_up ..).toRadial
  intro r _
  by_cases h : r ∈ B
  · rw [B.up_of_mem _ _ h, D.up_of_mem _ _ (hBD h)]
  · rw [B.up_of_notMem _ _ h]
    by_cases hd : r ∈ D
    · rw [D.up_of_mem _ _ hd]
      exact le_max_left _ _
    · rw [D.up_of_notMem _ _ hd]

/-- A full ordinary marker may be charged against the empty context. -/
theorem markerWhole (D : Band) (H : ℝ) (hH : 0 ≤ H) :
    ((Test.win (Win.marker I x tx) D H).read Z).UB ⊥
      (Asymptotic.const Z.U (I.mass * (logSize D * H))) := by
  let w := Win.marker I x tx
  rw [Test.read_win, Win.slope_one (w := w) rfl]
  have hb := w.read_ub_bot Z (D := D) hH (le_refl (0:ℝ))
  rw [zero_mul,add_zero] at hb
  exact hb

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.markerMargin
#print axioms Erdos366.Skeleton.Neutral.markerWhole
