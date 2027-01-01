import CZ12Product
import CZ12Test

namespace Erdos366.RunFactors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

open Erdos366.SourceCost Erdos366.UniformStep

open Erdos366.PacketCosts
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Module Erdos366.LinearGate Erdos366.DigitPrice Erdos366.ReturnGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.ShadowHeight
open Erdos366.WidthRange Erdos366.RawPacket Erdos366.RingGate
set_option maxHeartbeats 10500000
set_option maxRecDepth 11500
open Erdos366.RawPacket Erdos366.ShadowField Erdos366.ShadowProduct
open Erdos366.RingGate Erdos366.ImageGate

open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate Erdos366.BillIdentity
open Erdos366.PacketFamily

open Erdos366.MarkerFee

open OAI.NumberTheory.Beal.Profile
open Erdos366.FreshGate (raw)
open scoped NumberField

variable {β K : Type} [Fintype β] [Fintype K] [Nonempty K]
  {G : ℕ} {δ : 𝓞 E} {tag : β → Sector} {I : Sector} {t : Tree β Unit}

/-- A supplied grouping, marker layout and initial family suffice.
Select the multipliers and install the whole level before choosing
any test. The order of the stages is exactly the given one. -/
theorem level [IsGalois ℚ E] {v : FinPlace E} {L : ScaledModel v 0}
    {S : WindowPrice.System E} (repr : Represents S L)
    {C : ℝ} (hc : 0 < C) (D n s d : ℕ) (A : ℝ) :
    ∀ᶠ G : ℕ in atTop,
    ∀ {β K J : Type} [Fintype β] [Fintype K] [Nonempty K] [Fintype J]
      {k : ℕ} {δ : 𝓞 E} {tag : β → Sector} {I : Sector} {t : Tree β Unit}
      {V : ℝ} {c : β → ℝ} {lists : ℕ → K → List (Entry β E)}
      {ps : Fin k → ℕ} {R : Fin k → List (Entry β E)},
    k ≤ G^d → Ordered I t → labels tag t → depth t ≤ D →
    Centered (Erdos366.ShadowGate.radius G) (rootSector t) →
    (∀ i, 0 < c i) → 1 ≤ V → Real.log (fieldCost E) ≤ V → 2*V*((k:ℝ)+1) ≤ C*(G:ℝ)^s →
    ∀ e : Option (J × Gal(E/ℚ)) ≃ Fin k,
    Closing G V (ps (e none)) (R (e none)) →
    (∀ b : J, Singles G V (fun a => ps (e (some (b,a)))) (fun a => R (e (some (b,a))))) →
    (∀ j, Layout G C n tag t c (ps j) (lists j.val) (R j)) →
    (∀ j : Fin k, lists (j.val+1) = fun a => lists j.val a ++ R j) →
    ∀ start : Frame G δ K tag I t, Sized V start →
    ∃ (m : Fin k → β → Multiplier E) (f : ℕ → Frame G δ K tag I t),
      (∀ j, Slot G V (ps j) (R j) (m j)) ∧
      (∀ i, ∃ z : ℤ, z ≠ 0 ∧ ∏ j, ((m j i).value : E) = (z:E)) ∧
      f 0 = start ∧ (∀ j ≤ k, Sized (2*V*((j:ℝ)+1)) (f j)) ∧
      (∀ j : Fin k, Added (m j) (f j.val) (f (j.val+1))) ∧
      ∀ (order : List K), (∀ a, a ∈ order) → order.length = Fintype.card K →
      ∀ {Λ : Type} {W : Λ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (𝓞 E) (W i)]
        (support : Set ℕ), (∀ j, ps j ∉ support) → (∀ i, Output E support (W i)) →
      ∀ (φ : ∀ i, (K → Extension (batch G) δ) →ₗ[𝓞 E] W i)
        (depths : Λ → ℝ), (∀ i, 0 ≤ depths i ∧ depths i ≤ testTop G) → ∀ l : List Λ,
      let q := fun j => observe (f j) order φ depths l c (lists j)
      History C D n s k q ∧ max (price L (q 0) - price L (q k)) 0 ≤ 9 / (2 * (G:ℝ)^A) := by
  filter_upwards [uniform_level repr hc D n s d A, field_threshold E,log_large 4]
    with G bound base hl
  intro β K J _ _ _ _ k δ tag I t V c lists ps R hk ht lab hd centered pos one fixed cap
    e last groups layout append start init
  obtain ⟨m,slots,prod⟩ := multipliers e last groups
  have hg : 2 ≤ (G:ℝ) := by linarith only [base.1]
  obtain ⟨f,first,sizes,links⟩ := build L hg hl ht lab pos one fixed slots layout start init
  refine ⟨m,f,slots,prod,first,sizes,links,?_⟩
  intro order all size Λ W _ _ support outside kind φ depths hh l
  have hist := test_history ht lab hd centered pos one cap slots layout append sizes links
    order all size support outside kind φ depths hh l
  have loss := (bound k hk _ hist).2
  exact ⟨hist,max_le (by dsimp only; linarith only [loss]) (by positivity)⟩

end
end Erdos366.RunFactors
