import AI21Formula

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
  (V : Table A q γ E k)
local notation "π₀" => layout m k
local notation "w₀" => (fun j => a + w j)
local notation "g₀" => (tag (v := v) e g)

variable (B : Mat k (Local v.resPrime E)) (hB : IsUnit B)
  (R : Mat k (𝓞 E)) (hR : IsUnit R)
local notation "φ₁" => (Transport.coeff v.resPrime E)

def BothCosts (C : ℝ) [NeZero P] {n : ℕ} [NeZero n]
    (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n) : Prop :=
  (let N := B.map (residue v.resPrime E (exponent v.resPrime P + L))
   let he := tap_dvd (p' := v.resPrime) L P hd
   Visible Z I A e g q L d P b U H t pos π₀ D w₀ s hd hs he N ∧
   (High v.resPrime C P H →
     FirstCost Z I A e g q L d P b U H t pos D w a sep V s hd hs he N
       (outside φ₁ B hB))) ∧
  (let N := R.map (modO (P*n))
   Visible Z I A e g q L d P b U H t pos π₀ D w₀ s hd hs (dvd_refl (P*n)) N ∧
   (High v.resPrime C P H →
     FirstCost Z I A e g q L d P b U H t pos D w a sep V s hd hs (dvd_refl (P*n)) N
       (outside ((prism v.resPrime).const E) R hR)))

theorem both_costs (C : ℝ) [NeZero P] {n : ℕ} [NeZero n]
    (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n)
    {M : ℝ} (hM : 0 ≤ M) (hg : ∀ j, M ≤ t - (a+w j))
    (hb : Enough g₀ q pos D V (outside φ₁ B hB) M ∧
      Enough g₀ q pos D V (outside ((prism v.resPrime).const E) R hR) M)
    (h : TwoFlags Z I A e g q L d P b U H t pos π₀ D w₀ sep C s hd hs) :
    BothCosts Z I A e g q L d P b U H t pos D w a sep V B hB R hR C s hd hs := by
  obtain ⟨h1,h2⟩ := h.1 B hB
  obtain ⟨h3,h4⟩ := h.2 R hR
  exact ⟨⟨h1,fun hh => first_cost Z I A e g q L d P b U H t pos D w a sep V s hd hs
    _ _ φ₁ B hB hM hb.1 hg (h2 hh)⟩,⟨h3,fun hh =>
    first_cost Z I A e g q L d P b U H t pos D w a sep V s hd hs
    _ _ ((prism v.resPrime).const E) R hR hM hb.2 hg (h4 hh)⟩⟩

end
end Erdos366.HeadBlock
