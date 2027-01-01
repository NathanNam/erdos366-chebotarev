import AG21Both

namespace Erdos366.BlockFlag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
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
variable (a : β → Fin m → 𝓞 E) (t : ℝ)

variable (pos : β → Fin m) {α : Type} [Fintype α] (x : Fin m → α)

open Erdos366.Depth
open Erdos366.Primary
open Erdos366.Fibres
open scoped TensorProduct
variable [Fintype β] {k r : ℕ}

variable (π : Layout m k r) (D : Fin m → Fin k → 𝓞 E) (w : Fin k → ℝ)
    (sep : Separate A g pos) {cut : ℕ} {C : ℝ}


/-- Sufficient precision is chosen for the original profiles and H.
The root index can then be taken large, before choosing any flag. -/
def BlockAt (cut : ℕ) (C : ℝ) : Prop :=
  ∀ H : ℝ, t ≤ H → ∃ l : ℕ, 0 < l ∧
  ∀ L ≥ l, ∃ d₀ : ℕ, L < d₀ ∧ ∀ d ≥ d₀,
  ∀ (e : E →+* ℂ_[v.resPrime]) {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
  ∀ {k r : ℕ} (π : Layout m k r) (D : Fin m → Fin k → 𝓞 E)
    (w : Fin k → ℝ), (∀ j, 0 ≤ w j) → (∀ j, w j ≤ t) →
  ∀ (b : ℝ) (U : List β), (∀ i, i ∈ U) → ∀ s ≥ cut,
  ∀ (P n : ℕ) [NeZero P] [NeZero n] (hn : exponent v.resPrime n = L) (hsn : p^s ∣ n),
    Both Z I A e g q L d P b U H t pos π D w sep C s
      (hn ▸ primary_dvd v.resPrime n) hsn

/-- Both conclusions of Spectral 8206–8219 for the finite separated
profiles. Neither representatives nor compatibility conditions are
parameters. No ordered leading-block assertion is made. -/
theorem block_conclusion (ht : 0 ≤ t) (h : Separate A g pos) :
    ∃ (cut : ℕ) (C : ℝ), 0 < cut ∧ t < C ∧ BlockAt A g q t pos h cut C := by
  obtain ⟨a,ha,h₁⟩ := first_conclusion A g q t pos h ht
  obtain ⟨c,C,_,hC,h₂⟩ := portal_conclusion A g q t pos h ht
  refine ⟨max a c,C,ha.trans_le (le_max_left ..),hC,?_⟩
  intro H hH
  obtain ⟨l,hl,he⟩ := available q H A
  refine ⟨l,hl,?_⟩
  intro L hL
  obtain ⟨d₀,hd₀,hf⟩ := he L hL
  refine ⟨d₀,hd₀,?_⟩
  intro d hd e κ Z I hκ k r π D w hw hle b U hu s hs P n hP hn hex hsn
  have ia : Above A e g q t pos (max a c) := by
    intro H hH L d hf κ Z I hκ α inst x hx b U hu s hs
    exact h₁ e H hH L d hf Z I hκ x hx b U hu s ((le_max_left ..).trans hs)
  have ib : PortalAt A e g q t pos h (max a c) C := by
    intro H L d hf κ Z I hκ r X hx D ha b U hu s hs
    exact h₂ e H L d hf Z I hκ X hx D ha b U hu s ((le_max_right ..).trans hs)
  exact both_flags Z I A e g q L d P b U H t pos π D w h ht ia ib hH (hf d hd)
    hκ hu hw hle s hs (hex ▸ primary_dvd v.resPrime n) hsn hex

end
end Erdos366.BlockFlag
