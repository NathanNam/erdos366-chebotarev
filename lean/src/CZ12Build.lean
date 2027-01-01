import CZ12Advance
import CZ12Path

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

variable {v : FinPlace E} {L : ScaledModel v 0} {k D n s d : ℕ} {C V : ℝ}
  {c : β → ℝ} {lists : ℕ → K → List (Entry β E)}
  {ps : Fin k → ℕ} {additions : Fin k → List (Entry β E)}
  {m : Fin k → β → Multiplier E} {q : ℕ → Frame G δ K tag I t}

theorem enlarge_size {q : Frame G δ K tag I t} {x y : ℝ}
    (old : Sized x q) (h : x ≤ y) : Sized y q := by
  cases q with
  | mk ds B j b y built free => exact envelope_mono (ds:=ds) old h

/-- Construct the installed packets and keep all intermediate growth
bounds, without fixing a test. The number of packets and the starting
family are arbitrary. -/
theorem build (L : ScaledModel v 0)
    (hg : 2 ≤ (G:ℝ)) (hl : 4 ≤ Real.log G)
    (ht : Ordered I t) (lab : labels tag t) (pos : ∀ i, 0 < c i)
    (one : 1 ≤ V) (fixed : Real.log (fieldCost E) ≤ V)
    (slots : ∀ j, Slot G V (ps j) (additions j) (m j))
    (layout : ∀ j, Layout G C n tag t c (ps j) (lists j.val) (additions j))
    (start : Frame G δ K tag I t) (init : Sized V start) :
    ∃ f : ℕ → Frame G δ K tag I t, f 0 = start ∧
      (∀ j ≤ k, Sized (2*V*((j:ℝ)+1)) (f j)) ∧
      ∀ j : Fin k, Added (m j) (f j.val) (f (j.val+1)) := by
  refine path (fun j q => Sized (2*V*((j:ℝ)+1)) q)
    (fun j => Added (m j)) start ?_ ?_
  · apply enlarge_size init
    push_cast
    linarith only [one]
  · intro j a old
    obtain ⟨a',link⟩ := add_frame L hl ht lab (m j) a
    have e := advance_size hg (by linarith only [hl]) one fixed pos
      (slots j) (layout j) link j.val old
    exact ⟨a',link,by simpa only [Nat.cast_add,Nat.cast_one] using e⟩

end
end Erdos366.RunFactors
