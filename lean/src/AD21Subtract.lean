import AD21Gain

namespace Erdos366.Depth
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type} {m : ℕ}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
open Erdos366.Scalar
variable (a : β → Fin m → 𝓞 E) (t : ℝ)

variable [Fintype β] {R : ℝ}
  (hκ : 0 < κ) (hr : (v.resPrime.val:ℝ) ≤ R) (hb : Cells.support A ⊆ Iic R)
  (hu : ∀ i, i ∈ U) (ht : 0 ≤ t) (hH : 0 < H) (hle : t ≤ H)
  (hd : Ready A q (R*H) L d)
local notation "𝒥" => joint Z I A e g q L d b U H a
local notation "𝒯" => (Probe.tap (up (b+t)) : Probe Z.series I (fun _ => Fin m → ModO E (p^L)))

include hκ hr hb hu hH hd in
theorem zero_gain (hl : 0 < L) :
    (𝒥).cap (up b) =
      BProbe.scale Z.U I (H * frequencyMass A q - truncPrice A e g q H a 0) := by
  have hz := equal_depth Z I A e g q L d b U H a 0 hκ hr hb hu le_rfl hH hH.le hd hl
  rw [add_zero,sup_eq_left.mpr (joint_floor Z I A e g q L d b U H a)] at hz
  have h0 : (Probe.tap (up b) : Probe Z.series I (fun _ => Fin m → ModO E (p^L))).cap (up b)
      = 0 := sub_self _
  rwa [h0,sub_zero] at hz

include hκ hr hb hu ht hH hle hd in
/-- Exact finite-depth formula. Independence is not needed. -/
theorem meet_cost (hl : 0 < L) :
    (𝒥 ⊓ 𝒯).cap (up b) =
      BProbe.scale Z.U I (truncPrice A e g q H a t - truncPrice A e g q H a 0) := by
  rw [Prefix.price,zero_gain Z I A e g q L d b U H a hκ hr hb hu hH hd hl,
    equal_depth Z I A e g q L d b U H a t hκ hr hb hu ht hH hle hd hl,
    ← map_sub,sub_sub_sub_cancel_left]

end
end Erdos366.Depth
