import AB20Jet
import T68Upper

namespace Erdos366.Scalar
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
open OAI.NumberTheory.Beal.Jets

variable {m : ℕ} [NeZero m] [NeZero P]
/-- The input on an arbitrary common multiple of the chosen precision. -/
def onMod (hm : p^L ∣ m) :=
  (jet Z I A e g q L d b U H).pull (up b) (OAI.NumberTheory.Beal.Jets.down hm)

def residue (Z : ScaledModel v κ) (I : Sector) (E : Type) [Field E] [NumberField E]
    (b H : ℝ) {m P : ℕ} [NeZero m] [NeZero P] (h : P ∣ m) :=
  (Probe.tap (up (b+H)) : Probe Z.series I (fun _ => ModO E P)).pull (up b) (OAI.NumberTheory.Beal.Jets.down h)

theorem upper (hκ : 0 < κ) (hH : 0 ≤ H) :
    jet Z I A e g q L d b U H ≤ Probe.tap (up (b+H)) := by
  unfold jet
  induction U with
  | nil => exact Probe.tap_mono (by simp [hH])
  | cons j U ih =>
    refine sup_le ih (Tile.upper Z I e (g j) b (q j) L d hκ
      (depth_window (A.band j) hH) hH (Eventually.of_forall fun z => ?_))
    by_cases hz : z ∈ A.active j <;> simp [Cells.depth,hz,hH]

theorem onMod_upper (hm : p^L ∣ m) (hκ : 0 < κ) (hH : 0 ≤ H) :
    onMod Z I A e g q L d b U H hm ≤ Probe.tap (up (b+H)) := by
  unfold onMod
  apply Probe.le_iff.mpr
  intro W x hx
  exact World.has_pull.mpr ⟨hx.mono (Probe.tap_mono (by simp [hH])),
    (hx.post_tap (fun i z => OAI.NumberTheory.Beal.Jets.down hm i z)).mono (upper Z I A e g q L d b U H hκ hH)⟩

theorem onMod_cap (hm : p^L ∣ m) :
    (onMod Z I A e g q L d b U H hm).cap (up b) =
      (jet Z I A e g q L d b U H).cap (up b) :=
  Probe.cap_pull_of_surjective _ _ (jet_floor Z I A e g q L d b U H) (OAI.NumberTheory.Beal.Jets.surj_down hm)

omit [NeZero P] in
theorem onMod_times (hm : p^L ∣ m) :
    ((onMod Z I A e g q L d b U H hm).pull (up b) (times (fun _ => ModO E m) P)).cap (up b) =
      ((jet Z I A e g q L d b U H).pull (up b) (times (fun _ => ModO E (p^L)) P)).cap (up b) :=
  times_cap _ _ _ _ (OAI.NumberTheory.Beal.Jets.surj_down hm)

end
end Erdos366.Scalar
