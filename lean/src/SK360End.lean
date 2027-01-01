import SK360Expand
import SK360Supply
import SK359End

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

omit [IsGalois ℚ E] in
theorem same360 (hk : 0 < k) {A : Short T x y n j} {F G : F[n,j,hk,X]}
    (hF : expands360 T A F) (hG : expands360 T A G) (w : V[n,j,k])
    (hw : protects359 T F w) (ho : ordered359 T F w) :
    protects359 T G w ∧ ordered359 T G w := by
  have he : G.old = F.old := hG.2.2.trans hF.2.2.symm
  have hc : G.c = F.c := hG.1.trans hF.1.symm
  have hd : G.d = F.d := hG.2.1.trans hF.2.1.symm
  unfold protects359 ordered359
  rw [he,hc,hd]
  exact ⟨hw,ho⟩

def priority360 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, y ≠ 0 →
    ∀ (M : ℕ) (T : Slots E M), 385 ≤ M → NullPairs T →
    ∀ j k : ℕ, 0 < j → ∀ hk : 0 < k,
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ Even n ∧
      ∀ R : ℕ, ∃ (X : ℝ) (_ : 192 ≤ X) (C : Certified T x y n j), (R:ℝ) ≤ X ∧
        ∃ᶠ l in atTop, ∃ (F : (fixedBatch T n j).Layout hk X x y n)
          (w : Remaining (Supply T n j) (Move E n j) k →
            Remaining (Supply T n j) (Move E n j) k → ℕ),
          expands360 T (C.F l) F ∧ protects359 T F w ∧ ordered359 T F w

theorem layouts360 (h : priority360) : layouts349 := by
  intro K _ _ _ hi a b hy m R hm hr i t hj hk
  refine ⟨size358 K m i t * height360 K i t,3,
    one_le_mul_of_one_le_of_one_le one358 (factor_ge _ _ _),?_⟩
  intro N
  obtain ⟨p,hN,hp,he,hs⟩ := h K hi a b hy m R hm hr i t hj hk N
  refine ⟨p,hN,hp,he,?_⟩
  intro Z
  obtain ⟨Y,hY,C,hz,hfreq⟩ := hs Z
  obtain ⟨l,⟨F,w,hF,hw,ho⟩,⟨G,hG,hfit⟩⟩ :=
    (hfreq.and_eventually (actual360 R C hp he hj hk hY)).exists
  obtain ⟨hv,hv'⟩ := same360 R hk hF hG w hw ho
  obtain ⟨Q,hQ⟩ := transfer359 R hp hj hY G w hv hv' hfit
  exact ⟨Y,hY,Q,hz,hQ⟩

theorem upward4Priority (hc : selected74) (hr : priority360) (ho : EachStage (@Old))
    (scan : Erdos366Paper.HypothesisB) : Erdos366Paper.NoSolution :=
  upward4Sorted hc (layouts360 hr) ho scan


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.same360
#print axioms Erdos366.Skeleton.Neutral.priority360
#print axioms Erdos366.Skeleton.Neutral.layouts360
#print axioms Erdos366.Skeleton.Neutral.upward4Priority
