import AE21Shear
import AE21Retract
import AD21End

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
local notation "F" => (fun _ : Z.ι => shear X D (p^L))
local notation "Jₓ" => Prefix.joined Z I e L d b H U (X ∘ pos) (fun _ => A)
  (fun _ => g) (fun _ => q) (fun i => [i])
local notation "Jᵣ" => joint Z I A e g q L d b U H (fun i => lifted X D (pos i))

theorem shear_joint (hx : Function.Injective X) :
    (Jₓ).pull (up b) F = Jᵣ := by
  unfold joint rowRead Prefix.joined Scalar.jet
  induction U with
  | nil => simp only [List.foldr_nil,Probe.pull_tap]
  | cons i l ih =>
    rw [List.foldr_cons,List.foldr_cons,Probe.pull_sup,ih,compose]
    simp only [List.foldr_cons,List.foldr_nil,Probe.pull_sup,Probe.pull_tap,
      sup_eq_right.mpr (Probe.tap_le_pull _ _ _),Function.comp_apply,lifted_eq X D _ hx]

theorem multiplied_joint (hx : Function.Injective X) :
    ((Jₓ).pull (up b) (times (fun _ => Fin r → ModO E (p^L)) P)).pull (up b) F =
      (Jᵣ).pull (up b) (times (fun _ => Fin r → ModO E (p^L)) P) := by
  rw [← times_natural,shear_joint Z I A e g q L d b U H pos X D hx]

end
end Erdos366.Primary
