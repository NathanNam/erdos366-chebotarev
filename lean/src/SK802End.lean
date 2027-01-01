import SK786End
import SK767End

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


open Finset Real Erdos366.Register
variable {k : ℕ} (s : Spacing.Data k)
set_option maxHeartbeats 2900000
set_option maxRecDepth 19000

def interval802 (i : Fin k) : ℝ × ℝ := (s.a i,s.b i)

theorem pair802 {i j : Fin k} (h : i < j) :
    s.pair i j = rawBetween (interval802 s i) (interval802 s j) := by
  have hb := order784 s h
  have hc := (s.width i).trans_le hb
  have hd := hb.trans_lt (s.width j)
  rw [Spacing.Data.pair,integral786 (s.width i) hb (s.width j),change778]
  rw [show s.a j-s.b i+(s.b i-s.a i)=s.a j-s.a i by ring,
    show s.a j-s.b i+(s.b j-s.a j)=s.b j-s.b i by ring,
    show s.a j-s.a i+(s.b j-s.a j)=s.b j-s.a i by ring]
  simp only [interval802,weighted786,add_zero,rawBetween,
    abs_of_nonneg (sub_nonneg.mpr hb),abs_of_pos (sub_pos.mpr hc),
    abs_of_pos (sub_pos.mpr hd),abs_of_pos (sub_pos.mpr (hc.trans (s.width j)))]
  ring

def interaction802 :=
  ((∑ i, rawOne (s.q i,s.p i)) -
    (∑ i, ∑ j, if i = j then 0 else rawBetween (interval802 s i) (interval802 s j))/2)/2

theorem double802 :
    (∑ i, ∑ j, if i = j then 0 else rawBetween (interval802 s i) (interval802 s j)) =
    2 * ∑ i, ∑ j ∈ univ.filter (i < ·), s.pair i j := by
  let f (i j : Fin k) := if i < j then s.pair i j else 0
  have he (i j : Fin k) :
      (if i = j then 0 else rawBetween (interval802 s i) (interval802 s j)) =
        f i j + f j i := by
    unfold f
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_right h.ne,ite_eq_left h,ite_eq_right h.not_gt,add_zero,pair802 s h]
    · subst j
      simp
    · rw [ite_eq_right h.ne',ite_eq_right h.not_gt,ite_eq_left h,zero_add,pair802 s h,rawSymm]
  simp only [he,sum_add_distrib,sum_filter]
  have h : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  rw [h,two_mul]


theorem centered802 :
    (∑ i, (head758 (s.p i) - head758 (s.q i))) - s.P0 = interaction802 s - s.r / 2 := by
  have hm (i : Fin k) : s.m i = s.p i - s.q i := by
    simp only [Spacing.Data.m,Spacing.Data.p,Spacing.Data.q]
    split <;> ring
  have hh : (∑ i, (head758 (s.p i) - head758 (s.q i))) =
      ((∑ i, rawOne (s.q i,s.p i)) + (∑ i, s.m i * log (s.m i)) - s.r)/2 := by
    rw [Spacing.Data.r,← sum_add_distrib,← sum_sub_distrib,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [rawOne,head758,head758,hm i]
    ring
  rw [hh,Spacing.Data.P0,interaction802,double802]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.interval802
#print axioms Erdos366.Skeleton.Neutral.pair802
#print axioms Erdos366.Skeleton.Neutral.interaction802
#print axioms Erdos366.Skeleton.Neutral.double802
#print axioms Erdos366.Skeleton.Neutral.centered802
