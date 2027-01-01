import CT11Insert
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

variable {E : Type} [Field E] [NumberField E] {R : Type} [Ring R]
    {K X Y ι β : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y}
    {I : Sector} {H S : ℝ} {x : K → β → X → Vec ι}
    {t : Tree β Unit} {a₀ : K → β → ℝ} {f : Vec ι ≃+ R}

theorem build_all (E : Type) [Field E] [NumberField E] (f : Vec ι ≃+ R)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I t)
    (hx : ∀ a, Inputs A (x a) (a₀ a) t) (s : Finset K) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y)
      (j : Y → X) (b : Family Y) (z : K → Y → Vec ι),
      BuiltOn E A f I S H t x a₀ s B j b z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,_,_,_,_,_,_,start E A f I S H t x a₀⟩
  | @insert a s ha ih =>
    obtain ⟨Y,fy,ny,B,j,b,z,w⟩ := ih
    obtain ⟨Z,fz,nz,C,p,v,r,_,w'⟩ := add_packet w hS hH ht ha (hx a)
    exact ⟨Z,fz,nz,C,_,_,_,w'⟩

variable [Fintype K] {b : Family Y} {j : Y → X} {z : K → Y → Vec ι}

def outputs (f : Vec ι ≃+ R) (z : K → Y → Vec ι) (y : Y) (k : K) : R := f (z k y)

theorem joint_type (h : BuiltOn E A f I S H t x a₀ Finset.univ B j b z) :
    B.Typed (rootSector t) (outputs f z) := by
  intro y y' rel
  funext k
  exact congrArg f ((h.2.2.2.1 k (Finset.mem_univ k)).1 rel)

/-- The entire tuple is one output. The prescribed test may read
any additive maps of this tuple, without a separability requirement. -/
theorem family_prices (h : BuiltOn E A f I S H t x a₀ Finset.univ B j b z) :
    Prices E B b (rootSector t) (outputs f z) (∑ _k : K, expense ι t H S) :=
  h.2.2.1.prices E (joint_type h)

/-- In particular the two packets can have different inputs, and we
can price the sum of their actual outputs together with any marks. -/
theorem sum_prices (h : BuiltOn E A f I S H t x a₀ Finset.univ B j b z) (i k : K) :
    Prices E B b (rootSector t) (fun y => f (z i y) + f (z k y))
      (∑ _k : K, expense ι t H S) :=
  h.2.2.1.prices E ((joint_type h).post (fun w => w i + w k))

end
end Erdos366.PacketFamily
