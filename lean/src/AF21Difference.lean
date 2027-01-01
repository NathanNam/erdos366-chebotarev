import AF21Integral
import AE21Finite

namespace Erdos366.Fibres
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
open Erdos366.Primary

variable {r : ℕ} (X : Fin m → Fin r) (D : Fin m → Fin r → 𝓞 E)

variable [Fintype β]

/-- Difference after stabilization. The right side uses the actual
untruncated integral and a sum of within-coordinate contacts only. -/
def Cancels (C : ℝ) : Prop :=
  ∀ P : ℕ, 0 < P → ∀ H : ℝ, High v.resPrime C P H →
  ∀ {r : ℕ} (X : Fin m → Fin r) (D : Fin m → Fin r → 𝓞 E), Function.Injective X →
  (∀ a, Outer X (D a)) → ∀ (F : Coordinates v.resPrime E r) (w : Fin r → ℝ),
  (∀ j, 0 ≤ w j) → (∀ j, w j ≤ t) → ∀ hb : Free A (tag (v := v) e g) (graph pos X D),
    Primary.charge A e g q P H (graph pos X D) F w -
      Primary.charge A e g q P H (graph pos X D) (LinearEquiv.refl _ _) (fun _ => 0) =
    (∫ u in Cells.base v.resPrime, Transport.cost
      (data A (tag (v := v) e g) q (graph pos X D) hb) F w u / u^2) -
      scalar_sum A (tag (v := v) e g) q pos

theorem one_embedding (h : Separate A g pos) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ Cancels A e g q t pos C := by
  have hf := unit_free A e g pos h
  obtain ⟨C,hC,hi⟩ := integral_graph A _ q pos hf t
  refine ⟨C,hC,?_⟩
  intro P hP H hH r X D hx ha F w hw hw' hb
  have h₁ := hi P hP H hH X D hx ha F w hw hw' hb
  have h₂ := hi P hP H hH X D hx ha (LinearEquiv.refl _ _) (fun _ => 0)
    (fun _ => le_rfl) (fun _ => ht) hb
  rw [zero_integral A _ q pos hf X D hx ha _ hb] at h₂
  unfold Primary.charge
  rw [h₁,h₂,add_sub_add_right_eq_sub]

end
end Erdos366.Fibres
