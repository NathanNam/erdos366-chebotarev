import SK1494Blocks
import SK1494Floors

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

variable {R : Type} [Ring R]
    {K N X Y U V ι β : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype U] [Nonempty U] [Fintype V] [Nonempty V] [Fintype K] [Fintype N]
    [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y} {A' : Env U} {B' : Env V}
    {I : Sector} {H T : ℝ} {g : K → β → X → Vec ι} {g' : N → β → U → Vec ι}
    {t : Tree β Unit} {a : K → β → ℝ} {a' : N → β → ℝ} {f : Vec ι ≃+ R}
    {j : Y → X} {j' : V → U} {b : Family Y} {b' : Family V}
    {z : K → Y → Vec ι} {z' : N → V → Vec ι}

omit [IsGalois ℚ E] in
theorem builtProd1494
    (u : BuiltOn E A f I T H t g a Finset.univ B j b z)
    (w : BuiltOn E A' f I T H t g' a' Finset.univ B' j' b' z') :
    BuiltOn E (A.prod A') f I T H t (leaves1494 g g') (Sum.elim a a') Finset.univ
      (B.prod B') (Prod.map j j') (jointBody1494 b b') (blocks1494 z z') := by
  refine ⟨fun _ _ _ h => ⟨u.1 h.1,w.1 h.2⟩,floorProd1494 u.2.1 w.2.1,?_,
    fun i _ => bounds1494 u w i,?_⟩
  · rw [Fintype.sum_sum_type]
    exact (u.2.2.1.pull (Env.local_fst (B:=B'))).join (w.2.2.1.pull (Env.local_snd (A:=B)))
  intro v κ Z
  rw [actualProd1494 Z B B' u.2.1 w.2.1]
  constructor
  · rw [Fintype.sum_sum_type,← base_prod Z A A']
    exact replayProd1494 (u.2.2.2.2 Z).1 (w.2.2.2.2 Z).1
  intro i _ h hh
  cases i with
  | inl k =>
    exact keep_shadow ((u.2.2.2.2 Z).2 k (Finset.mem_univ _) h hh)
      ((actual Z B b).prod_ext_left (actual Z B' b'))
  | inr k =>
    exact keep_shadow ((w.2.2.2.2 Z).2 k (Finset.mem_univ _) h hh)
      ((actual Z B b).prod_ext_right (actual Z B' b'))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.builtProd1494
