import SK375Layout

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


open Global366.SlotEnergy.Component
open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000
variable {M k j : ℕ} {X : ℝ} (T : Slots E M)
local notation "W[" n "," j "]" => fixedBatch T n j
local notation "L[" n "," j "]" => Lowering (Supply T n j) (Move E n j)
local notation "U[" n "," j "," k "]" => Remaining (Supply T n j) (Move E n j) k
open Census Interlace LiftChain

def compactOrder375 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, y ≠ 0 →
    ∀ (M : ℕ) (T : Slots E M), 385 ≤ M → NullPairs T →
    ∀ j : ℕ, 0 < j →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ Even n ∧
      ∃ C : Certified T x y n j, ∃ᶠ l in atTop, consecutive375 T (C.F l).r

theorem intervals375 (h : compactOrder375) : intervals370 := by
  intro K _ _ _ hi a b hy m R hm hr i t hj hk N
  obtain ⟨p,hN,hp,he,C,hfreq⟩ := h K hi a b hy m R hm hr i hj N
  refine ⟨p,hN,hp,he,?_⟩
  intro Z
  let Y : ℝ := max 192 (Z:ℝ)
  have hY : 192 ≤ Y := le_max_left _ _
  refine ⟨Y,hY,C,le_max_right _ _,hfreq.mono ?_⟩
  intro l hl
  exact expand375 R he hj hk hY (C.F l) hl

theorem upward4CompactOrder (hc : selected74) (hr : compactOrder375) (ho : EachStage (@Old))
    (scan : Erdos366Paper.HypothesisB) : Erdos366Paper.NoSolution :=
  upward4PhaseOrder hc (intervals375 hr) ho scan


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.compactOrder375
#print axioms Erdos366.Skeleton.Neutral.intervals375
#print axioms Erdos366.Skeleton.Neutral.upward4CompactOrder
