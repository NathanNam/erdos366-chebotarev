import AK21Portal
import AI21Ready

namespace Erdos366.ManyBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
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

def ManyAt (cut : ℕ) (C : ℝ) : Prop :=
  ∀ H : ℝ, t ≤ H → ∃ l₀ : ℕ, 0 < l₀ ∧
  ∀ L ≥ l₀, ∃ d₁ : ℕ, L < d₁ ∧ ∀ d ≥ d₁,
  ∀ (e : E →+* ℂ_[v.resPrime]) {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
  ∀ (b : ℝ) (U : List β), (∀ i, i ∈ U) → ∀ s ≥ cut,
  ∀ (P n : ℕ) [NeZero P] [NeZero n] (hn : exponent v.resPrime n = L) (hsn : p^s ∣ n),
    BothLists Z I A e g q L d P b U H t pos D B₀ a sep (tables e) (assign e)
      X R C s (hn ▸ primary_dvd v.resPrime n) hsn

theorem transfer (cut : ℕ) (C : ℝ)
    (hg : ∀ e, Together A e g q B₀ a (tables e) (assign e) X R)
    (h : OneAt A g q t pos D d₀ 0 sep (assemble B₀ X).val (assemble B₀ X).property (assemble B₀ R).val (assemble B₀ R).property tables cut C) :
    ManyAt A g q t pos D B₀ a sep X R tables assign cut C := by
  intro H hH
  obtain ⟨l₀,hl,hL⟩ := h H hH
  refine ⟨l₀,hl,?_⟩
  intro L hL'
  obtain ⟨d₁,hd₁,hD⟩ := hL L hL'
  refine ⟨d₁,hd₁,?_⟩
  intro d hd e κ Z I hκ b U hu s hs P n hP hn hex hsn
  exact both_lists Z I A e g q L d P b U H t pos D B₀ a sep (tables e) (assign e)
    X R C s _ _ (hg e) (hD d hd e Z I hκ b U hu s hs P n hex hsn)

/-- Spectral 8221–8240 for a nonempty finite ordered list in the supplied
cell model. The thresholds precede the embeddings, model and scale. -/
theorem many_blocks :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : ℕ → ℝ, Gaps k M a →
      (∀ i, 0 ≤ shifted B₀ a i) →
      ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t ≥ t₀, (∀ j, shifted B₀ a j ≤ t) ∧
      ∃ (cut : ℕ) (C : ℝ), 0 < cut ∧ t < C ∧
      ManyAt A g q t pos D B₀ a sep X R tables assign cut C ∧
      ∀ P : ℕ, ∀ [NeZero P], ∃ H : ℝ, t < H ∧ High v.resPrime C P H ∧
      ∀ s ≥ cut, ∃ L > s, ∃ d₁ > L, ∀ d ≥ d₁,
      ∀ (e : E →+* ℂ_[v.resPrime]) {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
      ∀ (b : ℝ) (U : List β), (∀ i, i ∈ U) →
        ∃ hs : p^s ∣ p^L, BothLists Z I A e g q L d P b U H t pos D B₀ a sep
          (tables e) (assign e) X R C s (dvd_refl (p^L)) hs := by
  obtain ⟨M,hM,hg⟩ := joint_many q B₀ φ₁ X
    (fun e => tag (v := v) e g) assign tables ((prism v.resPrime).const E) R
  refine ⟨M,hM,?_⟩
  intro a hac hw
  have hd : ∀ j, 0 ≤ 0 + shifted B₀ a j := by simpa only [zero_add] using hw
  obtain ⟨t₀,ht₀,ht⟩ := HeadBlock.ready A g q pos D (shifted B₀ a) 0 sep
    (assemble B₀ X).val (assemble B₀ X).property (assemble B₀ R).val (assemble B₀ R).property tables hd
  refine ⟨t₀,ht₀,?_⟩
  intro t hT
  obtain ⟨hle,cut,C,hcut,hC,hOne,hRun⟩ := ht t hT
  refine ⟨by simpa only [zero_add] using hle,cut,C,hcut,hC,
    transfer A g q t pos D B₀ a sep X R tables assign cut C
      (hg a hac) hOne,?_⟩
  intro P hP
  obtain ⟨H,hH,hHigh,hL⟩ := hRun P
  refine ⟨H,hH,hHigh,?_⟩
  intro s hs
  obtain ⟨L,hL',d₁,hd₁,hD⟩ := hL s hs
  refine ⟨L,hL',d₁,hd₁,?_⟩
  intro d hdk e κ Z I hκ b U hu
  obtain ⟨hDiv,hBoth⟩ := hD d hdk e Z I hκ b U hu
  exact ⟨hDiv,both_lists Z I A e g q L d P b U H t pos D B₀ a sep (tables e) (assign e)
    X R C s _ _ (hg a hac e) hBoth⟩

end
end Erdos366.ManyBlocks
