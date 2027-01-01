import AE21Joint
import AE21Forms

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
  {ε : Type} (l : List (Fin m)) (f : ε → Fin r → 𝓞 E) (w : ε → Plane) (k : List ε)
local notation "F" => (fun _ : Z.ι => shear X D (p^L))
local notation "scaleP" => times (fun _ => Fin r → ModO E (p^L)) P
local notation "Jₓ" => Prefix.joined Z I e L d b H U (X ∘ pos) (fun _ => A)
  (fun _ => g) (fun _ => q) (fun i => [i])
local notation "Jᵣ" => joint Z I A e g q L d b U H (fun i => lifted X D (pos i))
local notation "G" => Prefix.graph Z.series I (up b) (up (b+t)) (dvd_refl (p^L)) (difference X D) l f w k
local notation "G₀" => Prefix.graph Z.series I (up b) (up (b+t)) (dvd_refl (p^L)) (axis E X) l f w k

theorem shear_gap (hx : Function.Injective X) (ha : ∀ i, Outer X (D i))
    (hf : ∀ i ∈ k, Outer X (f i)) :
    ((Jₓ).pull (up b) scaleP ⊓ G).cap (up b) =
    ((Jᵣ).pull (up b) scaleP).cap (up b) -
      ((((Jᵣ).pull (up b) scaleP) ⊔ G₀).cap (up b) - (G₀).cap (up b)) := by
  have h := shear_onto X D (p^L) ha
  have hg : Probe.tap (up b) ≤ G := (forms_floor _ _ _ _ _).trans le_sup_left
  have hj : Probe.tap (up b) ≤ (Jₓ).pull (up b) scaleP := Probe.tap_le_pull _ _ _
  rw [← Probe.cap_pull_of_surjective F _ (le_inf hj hg) (Eventually.of_forall fun _ => h),
    ← Prefix.meet_surj _ _ h hj hg,multiplied_joint Z I A e g q L d P b U H pos X D hx,
    shear_graph X D _ _ _ hx ha l f w k hf,Prefix.price]

end
end Erdos366.Primary
