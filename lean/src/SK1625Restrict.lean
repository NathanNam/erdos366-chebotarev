import SK1506End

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

open Erdos366.PacketFamily
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000

open Erdos366.SourceCost Erdos366.PacketCosts Erdos366.RunFactors
open Erdos366.RingGate Erdos366.ShadowField Erdos366.RawPacket Erdos366.ImageGate
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts


open Erdos366.UniformStep Erdos366.MarkerFee Erdos366.BillIdentity
open scoped BigOperators NumberField

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
  {J : Type} [Fintype J] [Nonempty J]


open Module Erdos366.LinearGate Erdos366.ReturnGate Erdos366.RestoreGate
open Erdos366.ShadowHeight Erdos366.WidthRange Erdos366.ShadowProduct
open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate OAI.NumberTheory.Beal.Profile
attribute [local instance] additive1501 scalar1501

omit [IsGalois ℚ E]
set_option maxHeartbeats 750000

def onePlan1625 (p : Plan d G) (a : Fin p.A) : Plan d G where
  A := 1
  many := one_pos
  out := p.out
  tag := p.tag
  pkt _ := p.pkt a
  mix := 1
  unimodular := by
    rw [show (1 : Matrix (Fin 1) (Fin 1) (𝓞 E)).mulVec = id from
      funext fun x => Matrix.one_mulVec x]
    exact Function.bijective_id
  width _ := p.width a
  reserveWidth _ := p.reserveWidth a
  floor _ := p.floor a
  κ₀ := p.κ₀
  pos := p.pos
  current := p.current
  old _ := p.old a

def swap1625 (c i : Alphabet d) : Fin 1 × Alphabet d ≃ Alphabet d × Fin 1 :=
  (Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.swap c i) (Equiv.refl _))

theorem point1625 (c i : Alphabet d) (j : Fin 1) :
    (swap1625 d c i).symm (i,j) = (j,c) := by
  simp [swap1625]

theorem net1625 (p : Plan d G) (a : Fin p.A) (c : Alphabet d)
    (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ) (b : ℝ) (j : Fin 1) :
    pieceNet228 d (onePlan1625 d p a) sys pr l b j c =
      pieceNet228 d p sys pr l b a c := by
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.onePlan1625
#print axioms Erdos366.Skeleton.Neutral.swap1625
#print axioms Erdos366.Skeleton.Neutral.point1625
#print axioms Erdos366.Skeleton.Neutral.net1625
