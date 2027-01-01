import SK370Bridge
import SK360End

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open Interlace Station LiftChain
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {M j k b : ℕ}

variable {X : ℝ} (T : Slots E M)
local notation "W[" n "," j "]" => fixedBatch T n j
local notation "F[" n "," j "," h "," X "]" => Batch.Layout (fixedBatch T n j) h X x y n
local notation "U[" n "," j "," k "]" => Remaining (Supply T n j) (Move E n j) k
local notation "V[" n "," j "," k "]" => U[n,j,k] → U[n,j,k] → ℕ

def intervals370 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, y ≠ 0 →
    ∀ (M : ℕ) (T : Slots E M), 385 ≤ M → NullPairs T →
    ∀ j k : ℕ, 0 < j → ∀ hk : 0 < k,
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ Even n ∧
      ∀ R : ℕ, ∃ (X : ℝ) (_ : 192 ≤ X) (C : Certified T x y n j), (R:ℝ) ≤ X ∧
        ∃ᶠ l in atTop, ∃ F : (fixedBatch T n j).Layout hk X x y n,
          expands360 T (C.F l) F ∧
          ∀ a b d, F.r a < F.r b → F.r b < F.r d →
            key370 T a = key370 T d → key370 T a = key370 T b

theorem priority370 (h : intervals370) : priority360 := by
  intro K _ _ _ hi a b hy m R hm hr i t hj hk N
  obtain ⟨p,hN,hp,he,hs⟩ := h K hi a b hy m R hm hr i t hj hk N
  refine ⟨p,hN,hp,he,?_⟩
  intro Z
  obtain ⟨Y,hY,C,hz,hfreq⟩ := hs Z
  refine ⟨Y,hY,C,hz,hfreq.mono ?_⟩
  intro l hl
  obtain ⟨F,hF,ho⟩ := hl
  obtain ⟨v,hv,hr'⟩ := combine370 R he hp hY F ho
  exact ⟨F,v,hF,hv,hr'⟩

theorem upward4PhaseOrder (hc : selected74) (hr : intervals370) (ho : EachStage (@Old))
    (scan : Erdos366Paper.HypothesisB) : Erdos366Paper.NoSolution :=
  upward4Priority hc (priority370 hr) ho scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.intervals370
#print axioms Erdos366.Skeleton.Neutral.priority370
#print axioms Erdos366.Skeleton.Neutral.upward4PhaseOrder
