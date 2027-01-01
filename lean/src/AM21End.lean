import AM21Ordered

namespace Erdos366.Leading
open Erdos366.SourceLists
open Erdos366.ManyBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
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
variable (t : ℝ)

variable (pos : β → Fin m)

open Erdos366.Depth
open Erdos366.Primary Erdos366.BlockFlag
open Erdos366.Fibres
open scoped TensorProduct
open Erdos366.HeadBlock Erdos366.GraphLift
variable [Fintype β] {k l : ℕ} {γ : Type} [Fintype γ]
  (D : Fin m → Fin l → 𝓞 E) (B₀ : Plan k l) (a : ℕ → ℝ) (sep : Separate A g pos)
local notation "π₀" => layout m l
local notation "d₀" => (shifted B₀ a)
local notation "g₀" => (tag (v := v) e g)

variable (X : Bases (Local v.resPrime E) B₀) (R : Bases (𝓞 E) B₀)
local notation "φ₁" => (Transport.coeff v.resPrime E)

variable (tables : (E →+* ℂ_[v.resPrime]) → Table A q γ E l)
  (assign : (E →+* ℂ_[v.resPrime]) → Allocation A q γ)

variable (Y : (E →+* ℂ_[v.resPrime]) → Data v.resPrime E l) (color : ℝ → γ)


/-- Spectral Theorem 6.21 for the finite separated profiles in this development.
Choose the digit and height bounds before the outer rows, block plan,
changed lists and bases. The ordered formula uses those very same bounds. -/
theorem theorem_6_21 (h : Separate A g pos) :
    ∃ (cuts : ℝ → ℕ) (prices : ℝ → ℝ),
      Uniform A g q pos h cuts prices ∧
      ∀ {k l : ℕ} (D : Fin m → Fin l → 𝓞 E) (B₀ : Plan k l)
        (X : Bases (Local v.resPrime E) B₀) (R : Bases (𝓞 E) B₀)
        (Y : (E →+* ℂ_[v.resPrime]) → Data v.resPrime E l),
        (∀ e, StepData (tag (v := v) e g) (Y e)) →
        (∀ e, Conditions B₀ (tag (v := v) e g) q pos D (Y e) A) →
        OrderedClause A g q pos D B₀ h X R Y cuts prices := by
  choose cuts prices hs using fun t : ℝ =>
    block_conclusion A g q (max 0 t) pos (le_max_left ..) h
  have hu : Uniform A g q pos h cuts prices := by
    intro t ht
    simpa only [max_eq_right ht] using hs t
  refine ⟨cuts,prices,hu,?_⟩
  intro k l D B₀ X R Y
  exact ordered A g q pos D B₀ h X R Y cuts prices hu

end
end Erdos366.Leading
