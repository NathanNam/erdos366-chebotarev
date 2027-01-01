import AH21Adjusted
import AH21Cover

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Classical
open Erdos366.Flag
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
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
variable [Fintype β] {k r : ℕ}

variable (π : Layout m k r) (D : Fin m → Fin k → 𝓞 E) (w : Fin k → ℝ)
    (sep : Separate A g pos) {cut : ℕ} {C : ℝ}

def TwoFlags (C : ℝ) [NeZero P] {n : ℕ} [NeZero n]
    (s : ℕ) (hd : p^L ∣ n) (hsn : p^s ∣ n) : Prop :=
  (∀ B : Mat k (Local v.resPrime E), ∀ hB : IsUnit B,
    let N := B.map (residue v.resPrime E (exponent v.resPrime P + L))
    let he := tap_dvd (p' := v.resPrime) L P hd
    Visible Z I A e g q L d P b U H t pos π D w s hd hsn he N ∧
    (High v.resPrime C P H →
      Adjusted Z I A e g q L d P b U H t pos π D w sep s hd hsn he N
        (coordinates π (Transport.coeff v.resPrime E) B hB))) ∧
  (∀ B : Mat k (𝓞 E), ∀ hB : IsUnit B,
    let N := B.map (modO (P*n))
    Visible Z I A e g q L d P b U H t pos π D w s hd hsn (dvd_refl (P*n)) N ∧
    (High v.resPrime C P H →
      Adjusted Z I A e g q L d P b U H t pos π D w sep s hd hsn (dvd_refl (P*n)) N
        (coordinates π ((prism v.resPrime).const E) B hB)))

def ChangeAt (cut : ℕ) (C : ℝ) : Prop :=
  ∀ H : ℝ, t ≤ H → ∃ l : ℕ, 0 < l ∧
  ∀ L ≥ l, ∃ d₀ : ℕ, L < d₀ ∧ ∀ d ≥ d₀,
  ∀ (e : E →+* ℂ_[v.resPrime]) {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
  ∀ {k r : ℕ} (π : Layout m k r) (D : Fin m → Fin k → 𝓞 E)
    (w : Fin k → ℝ), (∀ j, 0 ≤ w j) → (∀ j, w j ≤ t) →
  ∀ (b : ℝ) (U : List β), (∀ i, i ∈ U) → ∀ s ≥ cut,
  ∀ (P n : ℕ) [NeZero P] [NeZero n] (hn : exponent v.resPrime n = L) (hsn : p^s ∣ n),
    TwoFlags Z I A e g q L d P b U H t pos π D w sep C s
      (hn ▸ primary_dvd v.resPrime n) hsn


/-- Spectral 8362–8375 through the integrated determinant correction.
Both kinds of flag. The new signed volume is still to be split. -/
theorem capacity_change (ht : 0 ≤ t) (h : Separate A g pos) :
    ∃ (cut : ℕ) (C : ℝ), 0 < cut ∧ t < C ∧ ChangeAt A g q t pos h cut C := by
  obtain ⟨cut,C,hc,hC,hh⟩ := block_conclusion A g q t pos ht h
  refine ⟨cut,C,hc,hC,?_⟩
  intro H hH
  obtain ⟨l,hl,hL⟩ := hh H hH
  refine ⟨l,hl,?_⟩
  intro L hL'
  obtain ⟨d₀,hd₀,hD⟩ := hL L hL'
  refine ⟨d₀,hd₀,?_⟩
  intro d hd e κ Z I hκ k r π D w hw hle b U hu s hs P n hP hn hex hsn
  obtain ⟨a,z⟩ := hD d hd e Z I hκ π D w hw hle b U hu s hs P n hex hsn
  constructor
  · intro B hB
    exact ⟨(a B hB).1,fun hH' => adjust Z I A e g q L d P b U H t pos π D w h
      s _ _ _ _ _ ((a B hB).2 hH')⟩
  · intro B hB
    exact ⟨(z B hB).1,fun hH' => adjust Z I A e g q L d P b U H t pos π D w h
      s _ _ _ _ _ ((z B hB).2 hH')⟩

end
end Erdos366.GraphLift
