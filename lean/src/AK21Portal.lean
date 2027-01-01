import AK21Formula
import AI21Portal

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
  (V : Table A q γ E l) (r : Allocation A q γ)
local notation "π₀" => layout m l
local notation "d₀" => (shifted B₀ a)
local notation "g₀" => (tag (v := v) e g)

variable (X : Bases (Local v.resPrime E) B₀) (R : Bases (𝓞 E) B₀)
local notation "φ₁" => (Transport.coeff v.resPrime E)

def BothLists (C : ℝ) [NeZero P] {n : ℕ} [NeZero n]
    (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n) : Prop :=
  (let N := (assemble B₀ X).val.map (residue v.resPrime E (exponent v.resPrime P + L))
   let he := tap_dvd (p' := v.resPrime) L P hd
   Visible Z I A e g q L d P b U H t pos π₀ D d₀ s hd hs he N ∧
   (High v.resPrime C P H →
     ManyCost Z I A e g q L d P b U H t pos D B₀ a sep V r s hd hs he N
       φ₁ X)) ∧
  (let N := (assemble B₀ R).val.map (modO (P*n))
   Visible Z I A e g q L d P b U H t pos π₀ D d₀ s hd hs (dvd_refl (P*n)) N ∧
   (High v.resPrime C P H →
     ManyCost Z I A e g q L d P b U H t pos D B₀ a sep V r s hd hs (dvd_refl (P*n)) N
       ((prism v.resPrime).const E) R))

def Together : Prop :=
  Fits q B₀ φ₁ X g₀ r V a ∧ Fits q B₀ ((prism v.resPrime).const E) R g₀ r V a

theorem both_lists (C : ℝ) [NeZero P] {n : ℕ} [NeZero n]
    (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n)
    (hg : Together A e g q B₀ a V r X R)
    (h : BothCosts Z I A e g q L d P b U H t pos D d₀ 0 sep V
      (assemble B₀ X).val (assemble B₀ X).property (assemble B₀ R).val (assemble B₀ R).property C s hd hs) :
    BothLists Z I A e g q L d P b U H t pos D B₀ a sep V r X R C s hd hs := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := h
  refine ⟨⟨?_,fun hh => many_cost Z I A e g q L d P b U H t pos D B₀ a sep V r s hd hs
    _ _ φ₁ X hg.1 (h2 hh)⟩,⟨?_,fun hh =>
    many_cost Z I A e g q L d P b U H t pos D B₀ a sep V r s hd hs
    _ _ ((prism v.resPrime).const E) R hg.2 (h4 hh)⟩⟩
  · simpa only [zero_add] using h1
  · simpa only [zero_add] using h3

end
end Erdos366.ManyBlocks
