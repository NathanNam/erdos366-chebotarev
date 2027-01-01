import CS11Install
namespace Erdos366.PacketFamily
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

open Erdos366.RawPacket Erdos366.ShadowField Erdos366.ShadowProduct
open Erdos366.RingGate Erdos366.ImageGate
variable {E : Type} [Field E] [NumberField E] {G : ℕ}
    {β K X : Type} [Fintype β] {tag : β → Sector} {A : Env X} {t : Tree β Unit}

/-- The matrix and the letter both precede the laboratory. -/
def leaf_map (d : Erdos366.TwoCuts.Leaves E G tag A) :=
  replace d.f (Erdos366.ImageGate.inputs d.M d.L)

theorem leaf_inputs (d : Erdos366.TwoCuts.Leaves E G tag A) (ht : labels tag t) :
    ∃ a : β → ℝ, Inputs A (leaf_map d) a t := by
  let g := fun l (w : ↥(d.L l)) (ij : Fin (batch G) × Index E) =>
    (frame E).symm ((d.M l).mulVec w.val ij.1) ij.2
  let fl : ∀ l, Fintype ↥(d.L l) := d.fin
  obtain ⟨a,ha⟩ := finite_bounds g
  exact ⟨a,replace_inputs d.loc (tagged_inputs ht g ha)⟩

theorem all_inputs (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (ht : labels tag t) :
    ∃ a : K → β → ℝ, ∀ k, Inputs A (leaf_map (ds k)) (a k) t := by
  exact Classical.axiomOfChoice fun k => leaf_inputs (ds k) ht

variable [Finite X] [Nonempty X]
    {v : FinPlace E} {κ : ℝ} {R : Type} [Ring R]

theorem same_signals (d : Erdos366.TwoCuts.Leaves E G tag A) (L : ScaledModel v κ)
    (f : Vec (Fin (batch G) × Index E) ≃+ R) (n : β) (i : L.ι) :
    signals f (d.data L) n i = f ∘ leaf_map d n := rfl

end
end Erdos366.PacketFamily
