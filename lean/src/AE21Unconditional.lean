import AE21End

namespace Erdos366.Primary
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

variable (pos : β → Fin m) {α : Type} [Fintype α] (x : Fin m → α)

open Erdos366.Depth

variable [Fintype β] {R : ℝ}
    (F : Coordinates v.resPrime E m) (h : Fin m → ℝ)

def charge :=
  ∫ u in Cells.base v.resPrime, Cells.truncation A (tag (v := v) e g) q a F h P H u / u^2

local notation "𝒥" => Probe.pull (joint Z I A e g q L d b U H a) (up b)
    (times (fun _ => Fin m → ModO E (p^L)) P)

/-- Compute the first term on the graph rows with multiplier P, using
the identity flag at the floor on every input. -/
theorem unconditioned (hκ : 0 < κ) (hr : (p:ℝ) ≤ R) (hb : Cells.support A ⊆ Iic R)
    (hu : ∀ i, i ∈ U) (hH : 0 < H) (hd : Ready A q (R*H) L d) (hl : 0 < L) :
    (𝒥).cap (up b) =
      BProbe.scale Z.U I (H * frequencyMass A q -
         charge A e g q P H a (LinearEquiv.refl _ _) (fun _ => 0)) := by
  cases L with
  | zero => omega
  | succ l =>
    have he := Cells.capacity (Z := Z) I A e g q a P 1 (LinearEquiv.refl _ _)
      b U (fun _ => 0) H R hκ hr hb hu (fun _ => le_rfl) hH (fun _ => hH.le)
      (flag_rep (E := E) (m := m) (l+1) v.resPrime) hd
    have hf := flat_fits Z d H 0 l hr hκ hd.1 hd.2.1 le_rfl hH.le
    unfold Cells.actual Cells.sectorGain at he
    dsimp only at he
    rw [flat_flag Z I d b 0 l hκ le_rfl hf,add_zero,
      sup_eq_right.mpr (Probe.tap_le_pull _ _ _)] at he
    have hf0 : (Probe.tap (up b) : Probe Z.series I (fun _ => Fin m → ModO E (p^(l+1)))).cap
        (up b) = 0 := sub_self _
    rw [hf0,sub_zero] at he
    unfold joint charge frequencyMass
    exact he

end
end Erdos366.Primary
