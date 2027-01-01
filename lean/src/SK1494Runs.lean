import SK1494Pair
import SK1494Reach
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

omit [IsGalois ℚ E] in
theorem sameSize1494 {p q : Frame G δ K tag I t} (h : changed1494 p q)
    {H : ℝ} (u : Sized H p) : Sized H q := by
  unfold changed1494 at h
  induction h with
  | refl => exact u
  | tail _ e ih =>
    obtain ⟨X,U,Y,_,_,_,_,_,_,A,A',B,v,hv,ds,j,b,z,w,r,rfl,rfl⟩ := e
    exact ih

omit [IsGalois ℚ E] in
theorem pairSize1494 {p : Frame G δ K tag I t} {q : Frame G δ N tag I t}
    {H : ℝ} (u : Sized H p) (w : Sized H q) : Sized H (pairFrame1494 p q) := by
  cases p with
  | mk ds _ _ _ _ _ _ =>
    cases q with
    | mk ds' _ _ _ _ _ _ =>
      change Envelope (dsum1494 ds ds') H
      change Envelope ds H at u
      change Envelope ds' H at w
      rintro (i|i)
      · exact u i
      · exact w i

omit [IsGalois ℚ E] in
theorem run1494 (p : ℕ → Frame G δ K tag I t) (q : ℕ → Frame G δ N tag I t)
    (μ : ℕ → β → Multiplier E) (k : ℕ)
    (hp : ∀ i < k, Added (μ i) (p i) (p (i+1)))
    (hq : ∀ i < k, Added (μ i) (q i) (q (i+1))) :
    ∃ f : ℕ → Frame G δ (K ⊕ N) tag I t, f 0 = pairFrame1494 (p 0) (q 0) ∧
      (∀ i ≤ k, changed1494 (pairFrame1494 (p i) (q i)) (f i)) ∧
      ∀ i < k, Added (μ i) (f i) (f (i+1)) := by
  induction k with
  | zero =>
    refine ⟨fun i => pairFrame1494 (p i) (q i),rfl,fun i _ => Relation.ReflTransGen.refl,?_⟩
    intro i hi
    omega
  | succ k ih =>
    obtain ⟨f,hz,hc,ha⟩ := ih (fun i hi => hp i (by omega)) (fun i hi => hq i (by omega))
    obtain ⟨a,ua,va⟩ := merge1494 (hp k (Nat.lt_succ_self k)) (hq k (Nat.lt_succ_self k))
    obtain ⟨b,ub,vb⟩ := followed1494 (hc k le_rfl) ua
    refine ⟨fun i => if i = k+1 then b else f i,by simp [hz],?_,?_⟩
    · intro i hi
      dsimp only
      split
      · next h =>
        subst i
        exact (Relation.ReflTransGen.single va).trans vb
      exact hc i (by omega)
    intro i hi
    dsimp only
    rw [ite_eq_right (by omega : i ≠ k+1)]
    split
    · next h => obtain rfl : i = k := by omega
                exact ub
    exact ha i (by omega)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sameSize1494
#print axioms Erdos366.Skeleton.Neutral.pairSize1494
#print axioms Erdos366.Skeleton.Neutral.run1494
