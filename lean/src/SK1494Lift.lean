import SK1494Rewire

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

variable {β K N X Y U V : Type} [Fintype β] [Fintype K] [Fintype N]
  [Fintype X] [Nonempty X] [Fintype U] [Nonempty U]
  [Fintype Y] [Nonempty Y] [Fintype V] [Nonempty V]
  {tag : β → Sector} {A : Env X} {A' : Env U} {B : Env Y} {B' : Env V}
  {I : Sector} {t : Tree β Unit} {δ : 𝓞 E}
  {j : Y → X} {j' : V → U} {b : Family Y} {b' : Family V}
  {z : Y → K → Extension (batch G) δ} {z' : V → N → Extension (batch G) δ}
  {ds : K → Erdos366.TwoCuts.Leaves E G tag A} {ds' : N → Erdos366.TwoCuts.Leaves E G tag A'}

open Erdos366.UniformStep
open Erdos366.MarkerFee

variable [Nonempty K] [Nonempty N]

variable (m : β → Multiplier E)
omit [IsGalois ℚ E] [Fintype X] [Nonempty X] [Fintype U] [Nonempty U] [Nonempty K] in
theorem extendIso1494 {e : X ≃ U} (he : A.IsIso A' e) (K : Type) [Fintype K]
    (tag : β → Sector) (G : ℕ) :
    (A.prod (Erdos366.PacketFamily.digits K G tag m)).IsIso
      (A'.prod (Erdos366.PacketFamily.digits K G tag m))
      (Equiv.prodCongr e (Equiv.refl _)) := by
  intro I x y
  exact and_congr (he I x.1 y.1) Iff.rfl

omit [IsGalois ℚ E] [Fintype X] [Nonempty X] [Fintype U] [Nonempty U] [Nonempty K] in
theorem moveIso1494 {e : X ≃ U} (he : A.IsIso A' e)
    {ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (Erdos366.PacketFamily.digits K G tag m))}
    (h : Change ds m ns) :
    Change (relabel1494 he ds) m (relabel1494 (extendIso1494 m he K tag G) ns) :=
  ⟨h.1,h.2.1,fun i z a k => h.2.2 i (e.symm z.1,z.2) a k⟩

omit [IsGalois ℚ E] in
theorem lift1494 {a a' b : Frame G δ K tag I t} (p : Added m a b) (q : rewire1494 a a') :
    ∃ b', Added m a' b' ∧ rewire1494 b b' := by
  obtain ⟨X,U,Y,_,_,_,_,_,_,A,A',B,e,he,ds,j,b₀,z,u,r,rfl,rfl⟩ := q
  cases p with
  | mk _ _ _ ns v h c =>
    have iso := extendIso1494 m he K tag G
    exact ⟨_,Added.mk _ (relabelFormed1494 he u) (relabelIndep1494 he r)
      _ (relabelFormed1494 iso v) (relabelIndep1494 iso h) (moveIso1494 m he c),
      recode1494 iso v h⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extendIso1494
#print axioms Erdos366.Skeleton.Neutral.moveIso1494
#print axioms Erdos366.Skeleton.Neutral.lift1494
