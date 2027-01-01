import AB20Mass

namespace Erdos366.Scalar
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val

variable [Fintype β]

/-- Spectral 6.20 on the original finite pieces in one sector.
The two conclusions hold simultaneously on the very same input.
Only the capacity calculation needs the strict large-depth test. -/
theorem proposition_6_20 (h : Pieces A g) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
    ∀ H : ℝ, ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L ≥ L₀, ∃ d₀ : ℕ, L < d₀ ∧ ∀ d ≥ d₀,
    ∀ (P m : ℕ) [NeZero P] [NeZero m] (hm : p^L ∣ m) (hr : P ∣ m)
      (b : ℝ) (U : List β), (∀ j, j ∈ U) →
    let J := onMod Z I A e g q L d b U H hm
    let T := H * frequencyMass A q - contacts A e g q h
    let R := inverseMass A q * valP v.resPrime P
    let pull := J.pull (up b) (times (fun _ => ModO E m) P)
    (C*(1 + valP v.resPrime P) < H →
      J.cap (up b) = BProbe.scale Z.U I T ∧
      (J ⊓ residue Z I E b H hr).cap (up b) = BProbe.scale Z.U I R ∧
      pull.cap (up b) = BProbe.scale Z.U I (T - R)) ∧
    (∀ V : ℝ, 0 < V → V + peak A q P ≤ H → onMod Z I A e g q L d b U V hm ≤ pull) := by
  obtain ⟨C,hC,hCosts⟩ := self_overlap A e g q h
  refine ⟨C,hC,?_⟩
  intro κ Z I hκ H
  obtain ⟨l,hl,hOrder⟩ := scalar_order A e g q H
  by_cases hh : C < H
  · obtain ⟨l',hl',h'⟩ := hCosts Z I hκ H hh
    refine ⟨max l l',hl.trans_le (le_max_left ..),fun L hL => ?_⟩
    obtain ⟨d₁,h₁,f₁⟩ := hOrder L (le_of_max_le_left hL)
    obtain ⟨d₂,h₂,f₂⟩ := h' L (le_of_max_le_right hL)
    refine ⟨max d₁ d₂,h₁.trans_le (le_max_left ..),?_⟩
    intro d hd P m _ _ hm hr b U hU
    exact ⟨fun hp => f₂ d (le_of_max_le_right hd) P hp m hm hr b U hU,
      fun V hV hle => f₁ d (le_of_max_le_left hd) Z I hκ P (NeZero.pos P)
        V hV hle m hm b U⟩
  · refine ⟨l,hl,fun L hL => ?_⟩
    obtain ⟨k,hk,f⟩ := hOrder L hL
    refine ⟨k,hk,?_⟩
    intro d hd P m _ _ hm hr b U hU
    exact ⟨fun hp => (hh (depth_pos hC hp)).elim,
      fun V hV hle => f d hd Z I hκ P (NeZero.pos P) V hV hle m hm b U⟩

end
end Erdos366.Scalar
