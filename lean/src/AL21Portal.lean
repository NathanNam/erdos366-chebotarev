import AK21Portal
import AL21Formula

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
  (V : Table A q γ E l) (r : Allocation A q γ)
local notation "π₀" => layout m l
local notation "d₀" => (shifted B₀ a)
local notation "g₀" => (tag (v := v) e g)

variable (X : Bases (Local v.resPrime E) B₀) (R : Bases (𝓞 E) B₀)
local notation "φ₁" => (Transport.coeff v.resPrime E)

variable (F : Data v.resPrime E l) (color : ℝ → γ)

def ListRead (C : ℝ) [NeZero P] {n : ℕ} [NeZero n]
    (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n) : Prop :=
  (let N := (assemble B₀ X).val.map (residue v.resPrime E (exponent v.resPrime P + L))
   let he := tap_dvd (p' := v.resPrime) L P hd
   Visible Z I A e g q L d P b U H t pos π₀ D d₀ s hd hs he N ∧
   (High v.resPrime C P H →
     ListCost Z I A e g q L d P b U H t pos D B₀ a sep V r F color s hd hs he N
       φ₁ X)) ∧
  (let N := (assemble B₀ R).val.map (modO (P*n))
   Visible Z I A e g q L d P b U H t pos π₀ D d₀ s hd hs (dvd_refl (P*n)) N ∧
   (High v.resPrime C P H →
     ListCost Z I A e g q L d P b U H t pos D B₀ a sep V r F color s hd hs (dvd_refl (P*n)) N
       ((prism v.resPrime).const E) R))

theorem both_read (C : ℝ) [NeZero P] {n : ℕ} [NeZero n]
    (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n)
    (hc : ∀ y, MeasurableSet {u | color u = y})
    (hv : Realizes B₀ g₀ q pos D F color V r)
    (h : BothLists Z I A e g q L d P b U H t pos D B₀ a sep V r X R C s hd hs) :
    ListRead Z I A e g q L d P b U H t pos D B₀ a sep V r X R F color C s hd hs := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := h
  exact ⟨⟨h1,fun hh => list_cost Z I A e g q L d P b U H t pos D B₀ a sep V r F color
    s hd hs _ _ φ₁ X hc hv (h2 hh)⟩,h3,fun hh =>
    list_cost Z I A e g q L d P b U H t pos D B₀ a sep V r F color
    s hd hs _ _ ((prism v.resPrime).const E) R hc hv (h4 hh)⟩

end
end Erdos366.SourceLists
