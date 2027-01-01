import AM21Regular
import AM21Run
import AK21Offsets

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


variable (cuts : ℝ → ℕ) (prices : ℝ → ℝ)

def Uniform : Prop :=
  ∀ t : ℝ, 0 ≤ t → 0 < cuts t ∧ t < prices t ∧ BlockAt A g q t pos sep (cuts t) (prices t)

/-- The thresholds for the ordered readings are exactly those for the
unrestricted graph. No cell, coloring or allocation is part of this definition. -/
def OrderedClause : Prop :=
  (∀ e, Regular A e g q pos D B₀ X R Y) ∧
  ∃ M : ℝ, 0 ≤ M ∧
    (∃ a, Gaps k M a ∧ ∀ j, 0 ≤ shifted B₀ a j) ∧
    ∀ a : ℕ → ℝ, Gaps k M a → (∀ j, 0 ≤ shifted B₀ a j) →
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t ≥ t₀, (∀ j, shifted B₀ a j ≤ t) ∧
      Joint A g q t pos D B₀ a sep X R Y (cuts t) (prices t) ∧
      Feasible A g q t pos D B₀ a sep X R Y (cuts t) (prices t)

theorem ordered (h : Uniform A g q pos sep cuts prices)
    (hs : ∀ e, StepData (tag (v := v) e g) (Y e))
    (hv : ∀ e, Conditions B₀ (tag (v := v) e g) q pos D (Y e) A) :
    OrderedClause A g q pos D B₀ sep X R Y cuts prices := by
  obtain ⟨δ,fin,c,V,R₀,hc,hv₀⟩ :=
    realize_all B₀ q pos D (fun e => tag (v := v) e g) Y hs hv
  obtain ⟨M,hM,hg⟩ := joint_many q B₀ φ₁ X
    (fun e => tag (v := v) e g) R₀ V ((prism v.resPrime).const E) R
  obtain ⟨W,hW,hp⟩ := both_prices q pos D (frame B₀ φ₁ X)
    (fun e => tag (v := v) e g) V (frame B₀ ((prism v.resPrime).const E) R)
  refine ⟨fun e => regular A e g q pos D B₀ X R V R₀ Y c hc (hv₀ e),
    M,hM,ManyBlocks.feasible B₀ M hM,?_⟩
  intro a ha hw
  obtain ⟨B,hB⟩ := (finite_range (shifted B₀ a)).bddAbove
  refine ⟨max 0 (W+B),le_max_left ..,?_⟩
  intro t ht
  have ht' := (le_max_left _ _).trans ht
  have hgap : ∀ j, W ≤ t - shifted B₀ a j := fun j =>
    le_sub_iff_add_le.mpr ((add_le_add_right (hB (mem_range_self j)) W).trans
      ((le_max_right _ _).trans ht))
  have hle : ∀ j, shifted B₀ a j ≤ t := fun j => sub_nonneg.mp (hW.trans (hgap j))
  obtain ⟨_,hC,htg⟩ := h t ht'
  have hh := joint A g q t pos D B₀ a sep X R V R₀ Y c (cuts t) (prices t)
    hc hv₀ (hg a ha) hW hgap hp hw hle htg
  exact ⟨hle,hh,run A g q t pos D B₀ a sep X R Y (cuts t) (prices t) ht' hC hh⟩

end
end Erdos366.Leading
