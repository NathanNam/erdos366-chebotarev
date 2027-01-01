import AK21End
import AL21Portal

namespace Erdos366.SourceLists
open Erdos366.ManyBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000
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

def ListAt (cut : ℕ) (C : ℝ) : Prop :=
  ∀ H : ℝ, t ≤ H → ∃ l₀ : ℕ, 0 < l₀ ∧
  ∀ L ≥ l₀, ∃ d₁ : ℕ, L < d₁ ∧ ∀ d ≥ d₁,
  ∀ (e : E →+* ℂ_[v.resPrime]) {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
  ∀ (b : ℝ) (U : List β), (∀ i, i ∈ U) → ∀ s ≥ cut,
  ∀ (P n : ℕ) [NeZero P] [NeZero n] (hn : exponent v.resPrime n = L) (hsn : p^s ∣ n),
    ListRead Z I A e g q L d P b U H t pos D B₀ a sep (tables e) (assign e)
      X R (Y e) color C s (hn ▸ primary_dvd v.resPrime n) hsn

theorem apply_read (cut : ℕ) (C : ℝ)
    (hc : ∀ y, MeasurableSet {u | color u = y})
    (hv : ∀ e, Realizes B₀ (tag (v := v) e g) q pos D (Y e) color (tables e) (assign e))
    (h : ManyAt A g q t pos D B₀ a sep X R tables assign cut C) :
    ListAt A g q t pos D B₀ a sep X R tables assign Y color cut C := by
  intro H hH
  obtain ⟨l₀,hl,hL⟩ := h H hH
  refine ⟨l₀,hl,?_⟩
  intro L hL'
  obtain ⟨d₁,hd₁,hD⟩ := hL L hL'
  refine ⟨d₁,hd₁,?_⟩
  intro d hd e κ Z I hκ b U hu s hs P n hP hn hex hsn
  exact both_read Z I A e g q L d P b U H t pos D B₀ a sep (tables e) (assign e)
    X R (Y e) color C s _ _ hc (hv e) (hD d hd e Z I hκ b U hu s hs P n hex hsn)

/-- From the lists at the original positive frequencies to the two readings.
Neither cell tables nor measurable refinements are inputs. -/
theorem from_lists
    (hs : ∀ e, StepData (tag (v := v) e g) (Y e))
    (hv : ∀ e, Conditions B₀ (tag (v := v) e g) q pos D (Y e) A) :
    ∃ (δ : Type) (_ : Fintype δ) (c : ℝ → δ)
      (V : (E →+* ℂ_[v.resPrime]) → Table A q δ E l)
      (R₀ : (E →+* ℂ_[v.resPrime]) → Allocation A q δ),
      (∀ y, MeasurableSet {u | c u = y}) ∧
      (∀ e, Realizes B₀ (tag (v := v) e g) q pos D (Y e) c (V e) (R₀ e)) ∧
      (∀ e, ∑ j ∈ Finset.range k, sourceMass (tag (v := v) e g) (Y e) j = originalMass A q) ∧
      (∀ e j, IntegrableOn (fun x => sumOrders (tag (v := v) e g) (Y e) j x / x) (Ioi 0)) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : ℕ → ℝ, Gaps k M a →
      (∀ i, 0 ≤ shifted B₀ a i) →
      ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t ≥ t₀, (∀ j, shifted B₀ a j ≤ t) ∧
      ∃ (cut : ℕ) (C : ℝ), 0 < cut ∧ t < C ∧
      ListAt A g q t pos D B₀ a sep X R V R₀ Y c cut C ∧
      ∀ P : ℕ, ∀ [NeZero P], ∃ H : ℝ, t < H ∧ High v.resPrime C P H ∧
      ∀ s ≥ cut, ∃ L > s, ∃ d₁ > L, ∀ d ≥ d₁,
      ∀ (e : E →+* ℂ_[v.resPrime]) {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
      ∀ (b : ℝ) (U : List β), (∀ i, i ∈ U) →
        ∃ hs : p^s ∣ p^L, ListRead Z I A e g q L d P b U H t pos D B₀ a sep
          (V e) (R₀ e) X R (Y e) c C s (dvd_refl (p^L)) hs := by
  obtain ⟨δ,fin,c,V,R₀,hc,hv₀⟩ :=
    realize_all B₀ q pos D (fun e => tag (v := v) e g) Y hs hv
  obtain ⟨M,hM,ha⟩ := many_blocks A g q pos D B₀ sep X R V R₀
  refine ⟨δ,fin,c,V,R₀,hc,hv₀,fun e =>
    total_mass _ q (Y e) c (V e) (R₀ e) B₀ pos D hc (hv₀ e),
    fun e => integrable_order _ q (Y e) c (V e) (R₀ e) hc (hv₀ e).2.2,M,hM,?_⟩
  intro a hac hw
  obtain ⟨t₀,ht₀,ht⟩ := ha a hac hw
  refine ⟨t₀,ht₀,?_⟩
  intro t hT
  obtain ⟨hle,cut,C,hcut,hC,hMany,hRun⟩ := ht t hT
  refine ⟨hle,cut,C,hcut,hC,apply_read A g q t pos D B₀ a sep X R V R₀ Y c cut C hc hv₀ hMany,?_⟩
  intro P hP
  obtain ⟨H,hH,hHigh,hL⟩ := hRun P
  refine ⟨H,hH,hHigh,?_⟩
  intro s hs
  obtain ⟨L,hL',d₁,hd₁,hD⟩ := hL s hs
  refine ⟨L,hL',d₁,hd₁,?_⟩
  intro d hdk e κ Z I hκ b U hu
  obtain ⟨hDiv,hBoth⟩ := hD d hdk e Z I hκ b U hu
  exact ⟨hDiv,both_read Z I A e g q L d P b U H t pos D B₀ a sep (V e) (R₀ e)
    X R (Y e) c C s _ _ hc (hv₀ e) hBoth⟩

end
end Erdos366.SourceLists
