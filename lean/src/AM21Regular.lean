import AM21Correction
import AM21Volume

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


/-- All three original list expressions are integrable, including the
individual leading volumes for either basis convention. -/
def Regular : Prop :=
  (∀ u ∈ Cells.base v.resPrime, Finite (Occ (Y e) u)) ∧
  (∀ j, IntegrableOn (fun x => sumOrders g₀ (Y e) j x / x) (Ioi 0)) ∧
  (∑ j ∈ Finset.range k, sourceMass g₀ (Y e) j = originalMass A q) ∧
  IntegrableOn (fun x => original A g₀ q pos D (Y e) x) (Ioi 0) ∧
  (∀ j, IntegrableOn (fun u => lead B₀ φ₁ X (Y e) j u / u^2) (Cells.base v.resPrime)) ∧
  (∀ j, IntegrableOn (fun u =>
    lead B₀ ((prism v.resPrime).const E) R (Y e) j u / u^2) (Cells.base v.resPrime))

theorem regular (hc : ∀ y, MeasurableSet {u | color u = y})
    (hv : Realizes B₀ g₀ q pos D (Y e) color (tables e) (assign e)) :
    Regular A e g q pos D B₀ X R Y := by
  exact ⟨fun u => occ_finite g₀ q (Y e) u color (tables e) (assign e) hv.2.2,
    integrable_order g₀ q (Y e) color (tables e) (assign e) hc hv.2.2,
    total_mass g₀ q (Y e) color (tables e) (assign e) B₀ pos D hc hv,
    (integrated A g₀ q pos D (Y e) color (tables e) (assign e) hc hv.1 hv.2.2).1,
    fun j => (Leading.volume B₀ φ₁ X g₀ q (Y e) color (tables e) (assign e) hc hv.2.1 hv.2.2 j).1,
    fun j => (Leading.volume B₀ ((prism v.resPrime).const E) R g₀ q (Y e)
      color (tables e) (assign e) hc hv.2.1 hv.2.2 j).1⟩

end
end Erdos366.Leading
