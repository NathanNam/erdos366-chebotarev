import SK766End
import SK758End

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


open Finset Real Erdos366.A6
variable {D : Type} [LinearOrder D] [Fintype D] (s : Bands D)
set_option maxHeartbeats 2600000

def interaction767 :=
  ((∑ i, rawOne (s.q i,s.p i)) -
    (∑ i, ∑ j, if i = j then 0 else rawBetween (interval766 s i) (interval766 s j))/2)/2

theorem double767 :
    (∑ i, ∑ j, if i = j then 0 else rawBetween (interval766 s i) (interval766 s j)) =
    2 * ∑ i, ∑ j ∈ univ.filter (i < ·), s.pair i j := by
  let f (i j : D) := if i < j then s.pair i j else 0
  have he (i j : D) :
      (if i = j then 0 else rawBetween (interval766 s i) (interval766 s j)) =
        f i j + f j i := by
    unfold f
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_right h.ne,ite_eq_left h,ite_eq_right h.not_gt,add_zero,pair766 s h]
    · subst j
      simp
    · rw [ite_eq_right h.ne',ite_eq_right h.not_gt,ite_eq_left h,zero_add,pair766 s h,rawSymm]
  simp only [he,sum_add_distrib,sum_filter]
  have h : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  rw [h,two_mul]

theorem rate767 {Y : ℝ} (hy : 0 < Y) (V : ℝ) :
    rate758 s Y V = interaction767 s + s.r * log Y +
      (s.r * V + s.cap - s.r * Y^2)/(2*Y^2) := by
  have hh : (∑ i, (head758 (s.p i) - head758 (s.q i))) =
      ((∑ i, rawOne (s.q i,s.p i)) + (∑ i, s.m i * log (s.m i)) - s.r)/2 := by
    rw [Bands.r,← sum_add_distrib,← sum_sub_distrib,sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [rawOne,head758,← (ends758 s i).2.2]
    ring
  rw [rate758,hh,Bands.P0,interaction767,double767]
  field_simp
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.interaction767
#print axioms Erdos366.Skeleton.Neutral.double767
#print axioms Erdos366.Skeleton.Neutral.rate767
