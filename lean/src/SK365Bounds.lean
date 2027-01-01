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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station
variable {M k t cap : ℕ} {X : ℝ}
set_option maxHeartbeats 1600000

omit [IsGalois ℚ E] in
theorem emittedLower365 (A : Station E M) (R : Request E cap) (k t : ℕ) (X : ℝ)
    (g : Aut E) (u : ℝ) :
    A.extn (R.next k (t+1)) X g u ≤ A.emitted R k t X g u := by
  change A.fresh R k t X g u ≤ A.core (R.debit k t) g u + A.fresh R k t X g u
  exact Nat.le_add_left _ _

omit [IsGalois ℚ E] in
theorem emittedUpper365 (A : Station E M) (R : Request E cap) (hX : 192 ≤ X)
    (ht : t < 2*k) (g : Aut E) (u : ℝ) :
    A.emitted R k t X g u ≤ A.extn (R.next k t) X g u := by
  have hk : 0 < k := by omega
  have hstep : R.next k (t+1) ≤ R.next k t := fun i => (R.progress hk ht i g).1
  have hr := Station.extn_mono (A:=A) hstep X g u
  rw [← (A.compare_one R hk hX ht g u).2]
  refine max_le ?_ hr
  by_cases hh : ∃ i, A.hit i g u
  · obtain ⟨i,hi⟩ := hh
    rw [A.state_on R hk hX t hi,Station.extn_on hX hi]
    exact min_le_right _ _
  · push Not at hh
    simp only [Station.state, Pi.add_apply, Station.core_off hh, add_zero]
    exact Station.extn_mono (A:=A) (R.between hk t).1 X g u

omit [IsGalois ℚ E] in
theorem paths365 (R : Request E cap) {s : ℕ} (h : s ≤ t) (he : t ≤ 2*k)
    (g : Aut E) : R.next k t ≤ R.next k s := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    have hk : 0 < k := by omega
    exact le_trans (fun i => (R.progress hk he i g).1) (ih (by omega))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.emittedLower365
#print axioms Erdos366.Skeleton.Neutral.emittedUpper365
#print axioms Erdos366.Skeleton.Neutral.paths365
