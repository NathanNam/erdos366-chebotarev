import SK1836End
import CZ12Advance

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


omit [IsGalois ℚ E]
open Erdos366.RunFactors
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

variable {C H V : ℝ} {D n s : ℕ} {R : List (Entry β E)}
  {R₀ : K → List (Entry β E)} {c : β → ℝ} {m : β → Section1817 E}

inductive Added1837 (m : β → Section1817 E) :
    Frame G δ K tag I t → Frame G δ K tag I t → Prop where
  | mk {X : Type} [Fintype X] [Nonempty X] {A : Env X}
      (ds : K → Erdos366.TwoCuts.Leaves E G tag A)
      {Y : Type} [Fintype Y] [Nonempty Y] {B : Env Y}
      {j : Y → X} {b : Family Y} {y : Y → K → Extension (batch G) δ}
      (left : Formed ds δ I t B j b y) (old : Independent ds)
      (ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits1830 K G tag m)))
      {Z : Type} [Fintype Z] [Nonempty Z] {B' : Env Z}
      {k : Z → X × Erdos366.DigitPrice.Box K (batch G) (fun i => (m i).A)}
      {b' : Family Z} {z : Z → K → Extension (batch G) δ}
      (right : Formed ns δ I t B' k b' z) (new : Independent ns)
      (_chg : Change1833 ds m ns) :
      Added1837 m (.mk ds B j b y left old) (.mk ns B' k b' z right new)

#print axioms Added1837

def Cleared1837 (m : β → Section1817 E) (R : List (Entry β E)) (v : FinPlace E)
    (q : Frame G δ K tag I t) : Prop := by
  cases q with
  | mk ds _ _ _ _ _ _ =>
    exact ∀ sp : Split E v.resPrime.val, ∀ a l,
      clear1817 sp (over v) (used R l) (m l) ((ds a).L l)

theorem advance_test1837
    (ht : Ordered I t) (lab : labels tag t)
    (hd : depth t ≤ D) (centered : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector t))
    (pos : ∀ i, 0 < c i)
    (v : FinPlace E) (sp : Split E v.resPrime.val)
    (placed : Placed G v.resPrime.val R)
    (gen : ∀ l, ready1817 sp (over v) (used R l) (m l))
    (layout : Layout G C n tag t c v.resPrime.val R₀ R)
    {q q' : Frame G δ K tag I t} (link : Added1837 m q q') (ready : Cleared1837 m R v q) (old : Sized (C*(G:ℝ)^s) q)
    (order : List K) (all : ∀ a, a ∈ order) (size : order.length = Fintype.card K)
    {Λ : Type} {W : Λ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (𝓞 E) (W i)]
    (support : Set ℕ) (outside : v.resPrime.val ∉ support) (kind : ∀ i, Output E support (W i))
    (φ : ∀ i, (K → Extension (batch G) δ) →ₗ[𝓞 E] W i)
    (d : Λ → ℝ) (hh : ∀ i, 0 ≤ d i ∧ d i ≤ testTop G) (l : List Λ) :
    Move1836 C D n s (observe q order φ d l c R₀)
      (observe q' order φ d l c (fun a => R₀ a ++ R)) := by
  obtain ⟨ne,heights,gap,top,num,wt,lp,count,mass,longest,lengths,extra⟩ := layout
  cases link with
  | mk ds left free ns right fresh chg =>
    exact Move1836.step (v₀ := v) ds δ ht lab left m ns right chg ready hd centered sp pos ne
      heights gap gen placed top num wt lp count mass longest order all size support outside
      kind φ d hh l old lengths extra

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Cleared1837
#print axioms Erdos366.Skeleton.Neutral.advance_test1837
