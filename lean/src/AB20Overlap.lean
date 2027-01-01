import AB20Pulled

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

/-- Spectral 6.20(i), lines 8107–8118 and 8128–8146. The common
constant precedes every model. For a fixed large depth, the same precision
and reading index work for all admissible P, all multiples of both moduli,
and any enumeration covering the pieces, even with repetitions. -/
theorem self_overlap (h : Pieces A g) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
    ∀ H : ℝ, C < H → ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L ≥ L₀,
    ∃ d₀ : ℕ, L < d₀ ∧ ∀ d ≥ d₀, ∀ P : ℕ, ∀ [NeZero P],
      C*(1 + valP v.resPrime P) < H →
    ∀ m : ℕ, ∀ [NeZero m], ∀ (hm : p^L ∣ m) (hr : P ∣ m)
      (b : ℝ) (U : List β), (∀ j, j ∈ U) →
    let J := onMod Z I A e g q L d b U H hm
    let T := H * frequencyMass A q - contacts A e g q h
    let R := inverseMass A q * valP v.resPrime P
    J.cap (up b) = BProbe.scale Z.U I T ∧
    (J ⊓ residue Z I E b H hr).cap (up b) = BProbe.scale Z.U I R ∧
    (J.pull (up b) (times (fun _ => ModO E m) P)).cap (up b) = BProbe.scale Z.U I (T - R) := by
  obtain ⟨C,hC,hs⟩ := stable_exists A e g q h
  refine ⟨C,hC,?_⟩
  intro κ Z I hκ H hh
  obtain ⟨l,hl,h'⟩ := jet_costs Z I A e g q H hκ h hs (hC.trans hh)
  refine ⟨l,hl,fun L hL => ?_⟩
  obtain ⟨d₀,hd₀,hd⟩ := h' L hL
  refine ⟨d₀,hd₀,?_⟩
  intro d hD P hP hp m _ hm hr b U hU
  refine two_costs Z I A e g q L d P b U H hκ h (hC.trans hh) hm hr ?_
  rintro n (rfl|rfl)
  · exact hd d hD _ one_pos (by simpa [valP_one] using hh) b U hU
  · exact hd d hD _ (Nat.pos_of_ne_zero (NeZero.ne _)) hp b U hU

end
end Erdos366.Scalar
