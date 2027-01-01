import AM21Joint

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


def Feasible (cut : ℕ) (C : ℝ) : Prop :=
  ∀ P : ℕ, ∀ [NeZero P], ∃ H : ℝ, t < H ∧ High v.resPrime C P H ∧
    ∀ s ≥ cut, ∃ L > s, ∃ d₁ > L, ∀ d ≥ d₁,
    ∀ (e : E →+* ℂ_[v.resPrime]) {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
    ∀ (b : ℝ) (U : List β), (∀ i, i ∈ U) →
      ∃ hs : p^s ∣ p^L, Combined Z I A e g q L d P b U H t pos D B₀ a sep X R Y
        C s (dvd_refl (p^L)) hs

theorem run (cut : ℕ) (C : ℝ) (ht : 0 ≤ t) (hC : t < C)
    (h : Joint A g q t pos D B₀ a sep X R Y cut C) :
    Feasible A g q t pos D B₀ a sep X R Y cut C := by
  intro P hP
  let H := C * (1 + (-Real.log ‖(P:ℂ_[v.resPrime])‖)) + 1
  have high : High v.resPrime C P H := lt_add_one _
  have hHt := above_t ht hC high
  obtain ⟨l₀,_,hL⟩ := h H hHt.le
  refine ⟨H,hHt,high,?_⟩
  intro s hs
  let L := max l₀ (s+1)
  have hl : s < L := Nat.lt_succ_self s |>.trans_le (le_max_right ..)
  obtain ⟨d₁,hd₁,hD⟩ := hL L (le_max_left ..)
  refine ⟨L,hl,d₁,hd₁,?_⟩
  intro d hd e κ Z I hκ b U hu
  have hh := pow_dvd_pow p hl.le
  exact ⟨hh,hD d hd e Z I hκ b U hu s hs P (p^L)
    (Nat.factorization_pow_self v.resPrime.property) hh⟩

end
end Erdos366.Leading
