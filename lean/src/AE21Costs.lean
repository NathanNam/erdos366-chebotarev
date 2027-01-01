import AE21Flag
import AE21Unconditional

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

variable {r : ℕ} (X : Fin m → Fin r) (D : Fin m → Fin r → 𝓞 E)
    {ε : Type} (s : List (Fin m)) (f : ε → Fin r → 𝓞 E) (w : ε → Plane) (k : List ε)
    (M : Matrix (Fin r) (Fin r) (𝓞 E)) (F : Coordinates v.resPrime E r) (h : Fin r → ℝ)
    [Fintype β] {R : ℝ}
    (hκ : 0 < κ) (hr : (v.resPrime.val:ℝ) ≤ R) (hb : Cells.support A ⊆ Iic R)
    (hu : ∀ i, i ∈ U) (hH : 0 < H) (hd : Ready A q (R*H) L d) (hl : 0 < L)
    (hw : ∀ j, 0 ≤ h j) (hle : ∀ j, h j ≤ H)
    (hm : RepresentsFlag v.resPrime F L M)
    (hs : Lists X f w k M (fun j => up (b+h j)) (up (b+t)) s)

local notation "Γ" => (fun i => lifted X D (pos i))
local notation "Mₚ" => Probe.pull (joint Z I A e g q L d b U H Γ) (up b)
    (times (fun _ => Fin r → ModO E (p^L)) P)
local notation "Gₚ" => Prefix.graph Z.series I (up b) (up (b+t)) (dvd_refl (p^L)) (axis E X) s f w k
include hκ hr hb hu hH hd hl hw hle hm hs in
theorem conditioned :
    ((Mₚ ⊔ Gₚ).cap (up b) - (Gₚ).cap (up b)) =
    BProbe.scale Z.U I (H * frequencyMass A q - charge A e g q P H Γ F h) := by
  cases L with
  | zero => omega
  | succ l =>
    have he := Cells.capacity (Z := Z) I A e g q Γ P M F b U h H R
      hκ hr hb hu hw hH hle hm hd
    unfold Cells.actual Cells.sectorGain at he
    dsimp only at he
    rw [actual_flag Z I _ d b H t X s f w k M h hr hκ hd.1 hd.2.1 hw hle hl hs,sup_comm] at he
    unfold joint charge frequencyMass
    exact he

include hκ hr hb hu hH hd hl hw hle hm hs in
theorem finite_difference :
    (Mₚ).cap (up b) - ((Mₚ ⊔ Gₚ).cap (up b) - (Gₚ).cap (up b)) =
      BProbe.scale Z.U I (charge A e g q P H Γ F h -
        charge A e g q P H Γ (LinearEquiv.refl _ _) (fun _ => 0)) := by
  rw [unconditioned Z I A e g q L d P b U H Γ hκ hr hb hu hH hd hl,
    conditioned Z I A e g q L d P b U H t pos X D s f w k M F h hκ hr hb hu hH hd hl hw hle hm hs,
    ← map_sub,sub_sub_sub_cancel_left]

end
end Erdos366.Primary
