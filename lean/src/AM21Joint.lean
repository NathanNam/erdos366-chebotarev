import AM21Read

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


def Combined (C : ℝ) [NeZero P] {n : ℕ} [NeZero n]
    (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n) : Prop :=
  Both Z I A e g q L d P b U H t pos π₀ D d₀ sep C s hd hs ∧
    SourceRead Z I A e g q L d P b U H t pos D B₀ a sep X R (Y e) C s hd hs

def Joint (cut : ℕ) (C : ℝ) : Prop :=
  ∀ H : ℝ, t ≤ H → ∃ l₀ : ℕ, 0 < l₀ ∧
  ∀ L ≥ l₀, ∃ d₁ : ℕ, L < d₁ ∧ ∀ d ≥ d₁,
  ∀ (e : E →+* ℂ_[v.resPrime]) {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
  ∀ (b : ℝ) (U : List β), (∀ i, i ∈ U) → ∀ s ≥ cut,
  ∀ (P n : ℕ) [NeZero P] [NeZero n] (hn : exponent v.resPrime n = L) (hsn : p^s ∣ n),
    Combined Z I A e g q L d P b U H t pos D B₀ a sep X R Y C s (hn ▸ primary_dvd v.resPrime n) hsn

theorem joint (cut : ℕ) (C : ℝ)
    (hc : ∀ y, MeasurableSet {u | color u = y})
    (hv : ∀ e, Realizes B₀ (tag (v := v) e g) q pos D (Y e) color (tables e) (assign e))
    (hg : ∀ e, Together A e g q B₀ a (tables e) (assign e) X R)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ j, W ≤ t - d₀ j)
    (hb : ∀ e, Enough (tag (v := v) e g) q pos D (tables e) (frame B₀ φ₁ X) W ∧
      Enough (tag (v := v) e g) q pos D (tables e) (frame B₀ ((prism v.resPrime).const E) R) W)
    (hnn : ∀ j, 0 ≤ d₀ j) (hle : ∀ j, d₀ j ≤ t)
    (h : BlockAt A g q t pos sep cut C) :
    Joint A g q t pos D B₀ a sep X R Y cut C := by
  intro H hH
  obtain ⟨l₀,hl,hL⟩ := h H hH
  refine ⟨l₀,hl,?_⟩
  intro L hL'
  obtain ⟨d₁,hd₁,hD⟩ := hL L hL'
  refine ⟨d₁,hd₁,?_⟩
  intro d hd e κ Z I hκ b U hu s hs P n hP hn hex hsn
  have hx := hD d hd e Z I hκ π₀ D d₀ hnn hle b U hu s hs P n hex hsn
  exact ⟨hx,from_both Z I A e g q L d P b U H t pos D B₀ a sep (tables e) (assign e)
    X R (Y e) color C s _ _ hc (hv e) (hg e) hW hw (hb e) hx⟩

end
end Erdos366.Leading
