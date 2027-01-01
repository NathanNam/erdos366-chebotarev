import CY11Bound

namespace Erdos366.UniformStep
open Erdos366.DigitLifts Erdos366.SourceCost

noncomputable section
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


variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {L : ScaledModel v 0}
  {S : WindowPrice.System E} {C : ℝ} {D n s G : ℕ}

/-- The middle background, alphabet, output and test are the very same
Stage at the end of one move and the start of the next. -/
def History (C : ℝ) (D n s : ℕ) (m : ℕ) (f : ℕ → Stage E G) : Prop :=
  ∀ j < m, Move C D n s (f j) (f (j+1))

theorem products (L : ScaledModel v 0) {m : ℕ} {f : ℕ → Stage E G}
    (h : History C D n s m f) (h₀ : productLetters (f 0)) :
    ∀ j ≤ m, productLetters (f j) := by
  intro j hj
  induction j with
  | zero => exact h₀
  | succ j ih => exact preserve L (h j hj) (ih (by omega))

theorem uniform_level (repr : Represents S L) (hc : 0 < C) (D n s d : ℕ) (A : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (m : ℕ), m ≤ G^d → ∀ f : ℕ → Stage E G,
      History C D n s m f →
      (∀ j < m, bounded L (f j) ∧ bounded L (f (j+1))) ∧
      price L (f 0) ≤ price L (f m) + 9 / (2 * (G:ℝ)^A) := by
  filter_upwards [uniform_step repr hc D n s (A+d),field_threshold E] with G step base
  intro m hm f hist
  have point := fun j (hj : j < m) => step (f j) (f (j+1)) (hist j hj)
  exact ⟨fun j hj => ⟨(point j hj).1,(point j hj).2.1⟩,
    level_bound (by linarith only [base.1]) hm A (fun j => price L (f j))
      (fun j hj => (point j hj).2.2)⟩

/-- The indexed family is fixed outside the arbitrary power A. -/
theorem negligible (repr : Represents S L) (hc : 0 < C) (D n s d : ℕ)
    (m : ℕ → ℕ) (f : ∀ G : ℕ, ℕ → Stage E G)
    (hist : ∀ᶠ G : ℕ in atTop, m G ≤ G^d ∧ History C D n s (m G) (f G)) :
    ∀ A : ℝ, ∀ᶠ G : ℕ in atTop,
      max (price L (f G 0) - price L (f G (m G))) 0 ≤ 9 / (2 * (G:ℝ)^A) := by
  intro A
  filter_upwards [uniform_level repr hc D n s d A,hist] with G le h
  have comp := (le (m G) h.1 (f G) h.2).2
  exact max_le (by linarith only [comp]) (by positivity)

end
end Erdos366.UniformStep
