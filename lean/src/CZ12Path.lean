import CZ12Frame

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

/-- Choose one continuation for each step. At stage i+1 only the value
at i is used, so the resulting endpoints match definitionally. -/
theorem path {T : Type 1} {k : ℕ} (good : ℕ → T → Prop)
    (link : Fin k → T → T → Prop) (a : T) (ha : good 0 a)
    (next : ∀ j : Fin k, ∀ q, good j.val q →
      ∃ q', link j q q' ∧ good (j.val+1) q') :
    ∃ f : ℕ → T, f 0 = a ∧ (∀ j ≤ k, good j (f j)) ∧
      ∀ j : Fin k, link j (f j.val) (f (j.val+1)) := by
  let f : ℕ → T := Nat.rec a (fun i q =>
    if h : i < k ∧ good i q then (next ⟨i,h.1⟩ q h.2).choose else a)
  have step (i : ℕ) (hi : i < k) (hgood : good i (f i)) :
      link ⟨i,hi⟩ (f i) (f (i+1)) ∧ good (i+1) (f (i+1)) := by
    have h : i < k ∧ good i (f i) := ⟨hi,hgood⟩
    have eq : f (i+1) = (next ⟨i,hi⟩ (f i) hgood).choose := dite_eq_left h
    rw [eq]
    exact (next ⟨i,hi⟩ (f i) hgood).choose_spec
  have ok (i : ℕ) (hi : i ≤ k) : good i (f i) := by
    induction i with
    | zero => exact ha
    | succ i ih => exact (step i hi (ih (by omega))).2
  exact ⟨f,rfl,ok,fun j => (step j.val j.isLt (ok _ j.isLt.le)).1⟩

theorem first_frame (hg : 4 ≤ Real.log G) {X : Type} [Fintype X] [Nonempty X] {A : Env X}
    (ds : K → Erdos366.TwoCuts.Leaves E G tag A)
    (ht : Ordered I t) (lab : labels tag t) (free : Independent ds) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y) (j : Y → X)
      (b : Family Y) (y : Y → K → Extension (batch G) δ)
      (built : Formed ds δ I t B j b y),
      ∀ H, Envelope ds H → Sized H (Frame.mk ds B j b y built free) := by
  obtain ⟨Y,fy,ny,B,j,b,y,h⟩ := make_packets ds δ hg ht lab
  exact ⟨Y,fy,ny,B,j,b,y,h,fun _ e => e⟩

theorem add_frame {v : FinPlace E} (L : ScaledModel v 0) (hg : 4 ≤ Real.log G)
    (ht : Ordered I t) (lab : labels tag t) (m : β → Multiplier E)
    (q : Frame G δ K tag I t) : ∃ q', Added m q q' := by
  cases q with
  | mk ds B j b y built free =>
    obtain ⟨ns,Z,fz,nz,B',k,b',z,right,chg,fresh,_⟩ :=
      Erdos366.UniformStep.extend L hg ds δ ht lab built free m
    exact ⟨.mk ns B' k b' z right fresh,Added.mk ds built free ns right fresh chg⟩

end
end Erdos366.RunFactors
