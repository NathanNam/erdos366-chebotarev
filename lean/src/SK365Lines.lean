import SK365Bounds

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

variable (A : Station E M) (R Q : Request E cap)
  (hh : R.h = Q.h) (hl : R.l = Q.l) (hb : R.b = Q.b)
  (g : Aut E) (u : ℝ)

include hh hl hb in
omit [IsGalois ℚ E] in
theorem samePath365 (k t : ℕ) : R.next k t = Q.next k t := by
  funext i
  rw [Request.next, Request.next, hh, hl, hb]

include hh hl hb in
omit [IsGalois ℚ E] in
theorem sameLine365 (hX : 192 ≤ X) (a : Line k)
    (hy : ∀ i, R.y i g ≤ Q.y i g) : A.rows R k a X g u ≤ A.rows Q k a X g u := by
  cases a with
  | none =>
    change A.extn R.b X g u ≤ A.extn Q.b X g u
    rw [hb]
  | some t =>
    have hk : 0 < k := by have := t.isLt; omega
    change A.emitted R k t.val X g u ≤ A.emitted Q k t.val X g u
    rw [← (A.compare_one R hk hX t.isLt g u).2,← (A.compare_one Q hk hX t.isLt g u).2]
    have he := samePath365 R Q hh hl hb k
    unfold Station.fresh
    rw [he (t.val+1)]
    refine max_le_max ?_ le_rfl
    by_cases hit : ∃ i, A.hit i g u
    · obtain ⟨i,hi⟩ := hit
      rw [A.state_on R hk hX t.val hi,A.state_on Q hk hX t.val hi,he t.val]
      exact min_le_min (hy i) le_rfl
    · push Not at hit
      simp only [Station.state,Pi.add_apply,Station.core_off hit,hb,le_refl]

include hh hl hb in
omit [IsGalois ℚ E] in
theorem separate365 (hX : 192 ≤ X) (a d : Line k) (had : Grade.pos a < Grade.pos d) :
    A.rows R k a X g u ≤ A.rows Q k d X g u := by
  cases d with
  | none => exact (Nat.not_lt_zero _ had).elim
  | some j =>
    have hk : 0 < k := by have := j.isLt; omega
    refine le_trans ?_ (emittedLower365 A Q k j.val X g u)
    cases a with
    | none =>
      change A.extn R.b X g u ≤ _
      rw [hb]
      exact Station.extn_mono (A:=A) (Q.between hk _).1 X g u
    | some i =>
      have hji : j.val+1 ≤ i.val := by
        simp only [Grade.pos] at had
        omega
      refine le_trans (emittedUpper365 A R hX i.isLt g u) ?_
      rw [samePath365 R Q hh hl hb k i.val]
      exact Station.extn_mono (A:=A) (paths365 Q hji i.isLt.le g) X g u


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.samePath365
#print axioms Erdos366.Skeleton.Neutral.sameLine365
#print axioms Erdos366.Skeleton.Neutral.separate365
