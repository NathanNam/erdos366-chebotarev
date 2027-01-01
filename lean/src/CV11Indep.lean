import CT11Apply
namespace Erdos366.PacketCosts
noncomputable section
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


variable {E : Type} [Field E] [NumberField E] {G : ℕ}
    {β K X : Type} [Fintype β] [Fintype K] {tag : β → Sector} {A : Env X}

/-- Every packet and every leaf is free to choose an entire alphabet vector. -/
abbrev Letters (ds : K → Erdos366.TwoCuts.Leaves E G tag A) :=
  ∀ a, ∀ l, ↥((ds a).L l)

def productEnv (ds : K → Erdos366.TwoCuts.Leaves E G tag A) : Env (Letters ds) :=
  Env.pi fun a => Erdos366.RawPacket.background (fun l => ↥((ds a).L l)) tag

def assignment (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (x : X) : Letters ds :=
  fun a l => (ds a).f x l

/-- Exactly one assignment per tuple of vectors. Sector relations can also
be reconstructed from the tuple, so there is no latent tagged variable. -/
def Independent (ds : K → Erdos366.TwoCuts.Leaves E G tag A) : Prop :=
  Function.Bijective (assignment ds) ∧
  ∀ I x z, (∀ a l, tag l ≤ I → (ds a).f x l = (ds a).f z l) → A.rel I x z

theorem iso_of_independent (ds : K → Erdos366.TwoCuts.Leaves E G tag A)
    (h : Independent ds) :
    A.IsIso (productEnv ds) (Equiv.ofBijective _ h.1) := by
  intro I x z
  exact ⟨fun hz a => (ds a).loc hz, h.2 I x z⟩

/-- Discard any correlations in the template's input space. Use the full
product and the original matrices and alphabets. -/
def fresh (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (a : K) :
    Erdos366.TwoCuts.Leaves E G tag (productEnv ds) where
  M := (ds a).M
  L := (ds a).L
  fin := (ds a).fin
  ne := (ds a).ne
  a := (ds a).a
  hm := (ds a).hm
  ha := (ds a).ha
  hl := (ds a).hl
  f x := x a
  loc := fun _ _ _ h => h a

theorem fresh_independent (ds : K → Erdos366.TwoCuts.Leaves E G tag A) :
    Independent (fresh ds) := by
  exact ⟨⟨fun _ _ h => h,fun x => ⟨x,rfl⟩⟩,fun _ _ _ h => h⟩

theorem product_finite (ds : K → Erdos366.TwoCuts.Leaves E G tag A) :
    Finite (Letters ds) := by
  let : ∀ a l, Fintype ↥((ds a).L l) := fun a => (ds a).fin
  unfold Letters
  infer_instance

omit [Fintype K] in
theorem product_nonempty (ds : K → Erdos366.TwoCuts.Leaves E G tag A) :
    Nonempty (Letters ds) :=
  ⟨fun a l => ((ds a).ne l).some⟩

end
end Erdos366.PacketCosts
