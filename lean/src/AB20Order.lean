import AB20Piece
import AB20Overlap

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

/-- Assemble the inequalities as actual probes. The order comparison does
not use independence, a large-depth bound, or even a complete list. -/
theorem join_order (hκ : 0 < κ) (hP : 0 < P) {V : ℝ} (hV : 0 < V)
    (hh : V + peak A q P ≤ H) (hf : FitsAt A q H L d) :
    jet Z I A e g q L d b U V ≤
      (jet Z I A e g q L d b U H).pull (up b) (times (fun _ => ModO E (p^L)) P) := by
  obtain ⟨hH,ht⟩ := (peak_iff q P H A V).mp hh
  unfold jet
  induction U with
  | nil => exact Probe.tap_le_pull _ _ _
  | cons i U ih =>
    rw [List.foldr_cons,List.foldr_cons,Probe.pull_sup]
    exact sup_le_sup ih (piece_order Z I A e g q L d P b H hκ hP i hV hH (ht i) hf)

/-- Spectral 6.20(ii), lines 8119–8125 and 8148–8155. Here V is the
smaller depth. Indices depend on the larger depth and order data only.
The comparison is on the common quotient, including when P is a unit. -/
theorem scalar_order :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L ≥ L₀,
    ∃ d₀ : ℕ, L < d₀ ∧ ∀ d ≥ d₀,
    ∀ {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
    ∀ (P : ℕ), 0 < P → ∀ V : ℝ, 0 < V → V + peak A q P ≤ H →
    ∀ m : ℕ, ∀ [NeZero m], ∀ (hm : p^L ∣ m) (b : ℝ) (U : List β),
      onMod Z I A e g q L d b U V hm ≤
        (onMod Z I A e g q L d b U H hm).pull (up b) (times (fun _ => ModO E m) P) := by
  obtain ⟨l,hl,h⟩ := scalar_precision q H A
  refine ⟨l,hl,fun L hL => ?_⟩
  obtain ⟨k,hk,hd⟩ := h L hL
  refine ⟨k,hk,?_⟩
  intro d hD κ Z I hκ P hP V hV hh m hm0 hm b U
  unfold onMod
  rw [times_natural]
  exact Probe.pull_mono _ (join_order Z I A e g q L d P b U H hκ hP hV hh (hd d hD))

end
end Erdos366.Scalar
