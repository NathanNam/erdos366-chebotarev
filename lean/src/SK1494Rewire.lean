import SK1494Move
import SK1494Shuffle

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

def rewire1494 (p q : Frame G δ K tag I t) : Prop :=
  ∃ (X U Y : Type) (_ : Fintype X) (_ : Nonempty X) (_ : Fintype U) (_ : Nonempty U)
    (_ : Fintype Y) (_ : Nonempty Y)
    (A : Env X) (A' : Env U) (B : Env Y) (e : X ≃ U) (he : A.IsIso A' e)
    (ds : K → Erdos366.TwoCuts.Leaves E G tag A)
    (j : Y → X) (b : Family Y) (z : Y → K → Extension (batch G) δ)
    (u : Formed ds δ I t B j b z) (a : Independent ds),
    p = .mk ds B j b z u a ∧
    q = .mk _ B (e ∘ j) b z (relabelFormed1494 he u) (relabelIndep1494 he a)

omit [IsGalois ℚ E] in
theorem recode1494 {e : X ≃ U} (he : A.IsIso A' e) (u : Formed ds δ I t B j b z)
    (a : Independent ds) :
    rewire1494 (Frame.mk ds B j b z u a)
      (Frame.mk _ B (e ∘ j) b z (relabelFormed1494 he u) (relabelIndep1494 he a)) :=
  ⟨X,U,Y,_,_,_,_,_,_,A,A',B,e,he,ds,j,b,z,u,a,rfl,rfl⟩

omit [IsGalois ℚ E] [Fintype X] [Nonempty X] [Fintype U] [Nonempty U]
  [Fintype Y] [Nonempty Y] [Fintype K] [Nonempty K] in
theorem sameWindows1494 {e : X ≃ U} (he : A.IsIso A' e) {v : FinPlace E}
    (L₀ : ScaledModel v 0) (h : β → ℝ) (ε : ℝ) (R : K → List (Entry β E)) (l : List K) :
    Erdos366.SourceCost.windows L₀ (relabel1494 he ds) (e ∘ j) h ε R l =
    Erdos366.SourceCost.windows L₀ ds j h ε R l := by
  have hw (a : K) (r : Entry β E) (i : Fin (batch G)) :
      oneWindow L₀ (relabel1494 he ds) (e ∘ j) h ε a r i = oneWindow L₀ ds j h ε a r i := by
    simp only [oneWindow,relabel1494,alongLeaf1494,Function.comp_apply,Equiv.symm_apply_apply]
  unfold Erdos366.SourceCost.windows
  simp only [funext (hw _ _)]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rewire1494
#print axioms Erdos366.Skeleton.Neutral.recode1494
#print axioms Erdos366.Skeleton.Neutral.sameWindows1494
