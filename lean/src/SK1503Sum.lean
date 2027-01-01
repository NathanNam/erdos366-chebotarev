import SK1503Code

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

variable {J : Type} {X : J → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
  (A : ∀ j, Env (X j)) (T : ∀ j, Test E (A j))
  (b : ∀ j, Family (X j)) (e : J → ℝ)
  {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} (f : ∀ j, Y → X j)
  (h : ∀ j, B.Local (A j) (f j))

omit [IsGalois ℚ E] [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] in
theorem sumReal1503 (hc : ∀ j, extends1503 (T j) (b j) (e j))
    (s : Finset J) {v : FinPlace E} {κ : ℝ} (L₀ : ScaledModel v κ) :
    ∃ w : Family Y, ((∑ j ∈ s, Test.pull (h j) (T j)).read L₀).Realizes
      (fun k => w (L₀.series.lab k)) ∧
      Covers L₀ B w (fun P => ∑ j ∈ s, (b j P).comap (f j)) (∑ j ∈ s, e j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Test.read_zero]
    refine ⟨fun _ => 0,Internal.Read.realizes_bot,?_⟩
    intro Γ _ _
    rw [map_zero]
    exact .start
  | @insert j s hj ih =>
    obtain ⟨w,hw,cov⟩ := ih
    obtain ⟨q,hq,new⟩ := (hc j).2 (h j) L₀ cov
    refine ⟨fun P => w P + q P,?_,?_⟩
    · rw [Finset.sum_insert hj,add_comm,Test.read_add]
      exact hw.sup hq
    · simp only [Finset.sum_insert hj]
      simpa only [add_comm] using new

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sumReal1503
