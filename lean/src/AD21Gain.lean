import AD21Flat
import AD21Prices
import AD21Rows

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

include hκ hr hb hu ht hH hle hd in
/-- Conditional cost with the identity flag and a common tap depth,
on the literal tuple. The multiplier is one. -/
theorem equal_depth (hl : 0 < L) :
    (𝒥 ⊔ 𝒯).cap (up b) - (𝒯).cap (up b) =
      BProbe.scale Z.U I (H * frequencyMass A q - truncPrice A e g q H a t) := by
  cases L with
  | zero => omega
  | succ l =>
    have he := Cells.capacity (Z := Z) I A e g q a 1 1 (LinearEquiv.refl _ _)
      b U (fun _ => t) H R hκ hr hb hu (fun _ => ht) hH (fun _ => hle)
      (flag_rep (E := E) (m := m) (l+1) v.resPrime) hd
    have hf := flat_fits Z d H t l hr hκ hd.1 hd.2.1 ht hle
    unfold Cells.actual Cells.sectorGain at he
    dsimp only at he
    have one := times_one _ _ (joint_floor Z I A e g q (l+1) d b U H a)
    unfold joint at one
    rw [flat_flag Z I d b t l hκ ht hf,
      one,sup_comm] at he
    exact he

end
end Erdos366.Depth
