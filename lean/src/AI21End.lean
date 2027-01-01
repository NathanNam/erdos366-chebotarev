import AI21Portal

namespace Erdos366.HeadBlock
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
variable [Fintype β] {k : ℕ}
open Erdos366.GraphLift
variable {γ : Type} [Fintype γ] (D : Fin m → Fin k → 𝓞 E)
  (w : Fin k → ℝ) (a : ℝ) (sep : Separate A g pos)
local notation "π₀" => layout m k
local notation "w₀" => (fun j => a + w j)
local notation "g₀" => (tag (v := v) e g)

variable (B : Mat k (Local v.resPrime E)) (hB : IsUnit B)
  (R : Mat k (𝓞 E)) (hR : IsUnit R)
local notation "φ₁" => (Transport.coeff v.resPrime E)
variable (tables : (E →+* ℂ_[v.resPrime]) → Table A q γ E k)

def OneAt (cut : ℕ) (C : ℝ) : Prop :=
  ∀ H : ℝ, t ≤ H → ∃ l : ℕ, 0 < l ∧
  ∀ L ≥ l, ∃ d₀ : ℕ, L < d₀ ∧ ∀ d ≥ d₀,
  ∀ (e : E →+* ℂ_[v.resPrime]) {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
  ∀ (b : ℝ) (U : List β), (∀ i, i ∈ U) → ∀ s ≥ cut,
  ∀ (P n : ℕ) [NeZero P] [NeZero n] (hn : exponent v.resPrime n = L) (hsn : p^s ∣ n),
    BothCosts Z I A e g q L d P b U H t pos D w a sep (tables e) B hB R hR C s
      (hn ▸ primary_dvd v.resPrime n) hsn

/-- Spectral 8221–8240 for a single outer block. The common bound precedes
all shifts, the floor depth, the embedding and the scaled model. -/
theorem first_block :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : Fin k → ℝ) (a : ℝ), (∀ j, 0 ≤ a+w j) →
      ∀ t : ℝ, 0 ≤ t → (∀ j, M ≤ t - (a+w j)) →
        ∃ (cut : ℕ) (C : ℝ), 0 < cut ∧ t < C ∧
          OneAt A g q t pos D w a sep B hB R hR tables cut C := by
  obtain ⟨M,hM,hp⟩ := both_prices q pos D (outside φ₁ B hB)
    (fun e => tag (v := v) e g) tables (outside ((prism v.resPrime).const E) R hR)
  refine ⟨M,hM,?_⟩
  intro w a hw t ht hg
  have hle : ∀ j, a+w j ≤ t := fun j => sub_nonneg.mp (hM.trans (hg j))
  obtain ⟨cut,C,hc,hC,hh⟩ := capacity_change A g q t pos ht sep
  refine ⟨cut,C,hc,hC,?_⟩
  intro H hH
  obtain ⟨l,hl,hL⟩ := hh H hH
  refine ⟨l,hl,?_⟩
  intro L hL'
  obtain ⟨d₀,hd₀,hD⟩ := hL L hL'
  refine ⟨d₀,hd₀,?_⟩
  intro d hd e κ Z I hκ b U hu s hs P n hP hn hex hsn
  exact both_costs Z I A e g q L d P b U H t pos D w a sep (tables e) B hB R hR C s
    _ _ hM hg (hp e) (hD d hd e Z I hκ (layout m k) D (fun j => a+w j) hw hle b U hu s hs
      P n hex hsn)

end
end Erdos366.HeadBlock
