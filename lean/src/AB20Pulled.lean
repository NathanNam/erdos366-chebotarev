import AB20Meet
import AB20Constants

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

/-- At the original scalar readings, the whole right side is independent
of the common model. One pair of thresholds works for all multipliers
in the allowed range, all floors, and all complete reading orders. -/
theorem jet_costs (hκ : 0 < κ) (h : Pieces A g) {C : ℝ} (hs : ScalarStable A e g q h C)
    (hH : 0 < H) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L ≥ L₀, ∃ d₀ : ℕ, L < d₀ ∧ ∀ d ≥ d₀,
    ∀ P : ℕ, 0 < P → C*(1 + valP v.resPrime P) < H →
    ∀ (b : ℝ) (U : List β), (∀ j, j ∈ U) →
      ((jet Z I A e g q L d b U H).pull (up b) (times (fun _ => ModO E (p^L)) P)).cap (up b) =
        BProbe.scale Z.U I (H * frequencyMass A q - contacts A e g q h -
          inverseMass A q * valP v.resPrime P) := by
  have h₀ := (lemma_6_19 (Z := Z) I A e g q (ones E β) (LinearEquiv.refl _ _) 0
    hκ (trivial_flag v.resPrime E) (fun _ => le_rfl)).1
  obtain ⟨L₀,hL₀,hL⟩ := h₀ H hH (fun _ => hH.le)
  refine ⟨L₀,hL₀,fun L hl => ?_⟩
  obtain ⟨⟨M,hM⟩,d₀,hd₀,hd⟩ := hL L hl
  refine ⟨d₀,hd₀,fun d h' P hP hh b U hU => ?_⟩
  have he := hd d h' M hM P b U hU
  rw [gain_jet Z I A e g q L d P b U H hκ M,hs P hP H hh,← sub_sub] at he
  exact he

/-- Combine the scaled and unscaled costs after arbitrary quotient
reduction. The residue prefix lives on the same common input. -/
theorem two_costs (hκ : 0 < κ) (h : Pieces A g) (hH : 0 < H)
    {m : ℕ} [NeZero m] [NeZero P] (hm : p^L ∣ m) (hr : P ∣ m)
    (he : ∀ n : ℕ, n = 1 ∨ n = P →
      ((jet Z I A e g q L d b U H).pull (up b) (times (fun _ => ModO E (p^L)) n)).cap (up b) =
        BProbe.scale Z.U I (H * frequencyMass A q - contacts A e g q h -
          inverseMass A q * valP v.resPrime n)) :
    let J := onMod Z I A e g q L d b U H hm
    let T := H * frequencyMass A q - contacts A e g q h
    let R := inverseMass A q * valP v.resPrime P
    J.cap (up b) = BProbe.scale Z.U I T ∧
    (J ⊓ residue Z I E b H hr).cap (up b) = BProbe.scale Z.U I R ∧
    (J.pull (up b) (times (fun _ => ModO E m) P)).cap (up b) = BProbe.scale Z.U I (T - R) := by
  intro J T R
  have h1 := he 1 (.inl rfl)
  rw [times_one _ _ (jet_floor Z I A e g q L d b U H),valP_one,mul_zero,sub_zero] at h1
  have home : J.cap (up b) = BProbe.scale Z.U I T :=
    (onMod_cap Z I A e g q L d b U H hm).trans h1
  have hp : (J.pull (up b) (times (fun _ => ModO E m) P)).cap (up b) =
      BProbe.scale Z.U I (T-R) :=
    (onMod_times Z I A e g q L d P b U H hm).trans (he P (.inr rfl))
  refine ⟨home,?_,hp⟩
  exact (meet_cost Z I A e g q L d P b U H hm hr hκ hH.le).trans
    (by change J.cap _ - (J.pull _ _).cap _ = _
        rw [home,hp,← map_sub,sub_sub_cancel])

end
end Erdos366.Scalar
