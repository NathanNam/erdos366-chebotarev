import SK740End
import SK160Kernel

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


open Finset Real MeasureTheory Erdos366.A6
set_option maxHeartbeats 1300000

theorem shift766 (a b d : ℝ) : IntervalIntegrable (fun u => log (d-u)) volume a b := by
  have h : IntervalIntegrable log volume (d-a) (d-b) := intervalIntegral.intervalIntegrable_log'
  simpa only [sub_sub_cancel] using h.comp_sub_left d

theorem raw766 {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (∫ u in a..b, ∫ v in c..d, (1 : ℝ)/(v-u)) = rawBetween (a,b) (c,d) := by
  have h : (∫ u in a..b, ∫ v in c..d, (1 : ℝ)/(v-u)) =
      ∫ u in a..b, log (d-u) - log (c-u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hab.le] at hu
    have hc := sub_pos.mpr (hu.2.trans_lt hbc)
    have hd := sub_pos.mpr (hu.2.trans_lt (hbc.trans hcd))
    exact (intervalIntegral.integral_comp_sub_right (a:=c) (b:=d)
      (fun v : ℝ => 1 / v) u).trans ((integral_one_div_of_pos hc hd).trans (log_div hd.ne' hc.ne'))
  rw [h,intervalIntegral.integral_sub (shift766 a b d) (shift766 a b c),
    intervalIntegral.integral_comp_sub_left log d,intervalIntegral.integral_comp_sub_left log c,
    integral_log,integral_log]
  simp only [rawBetween,abs_of_pos (sub_pos.mpr (hab.trans (hbc.trans hcd))),
    abs_of_pos (sub_pos.mpr (hbc.trans hcd)),abs_of_pos (sub_pos.mpr (hab.trans hbc)),
    abs_of_pos (sub_pos.mpr hbc)]
  ring

variable {D : Type} [LinearOrder D] (s : Bands D)
def interval766 (i : D) : ℝ × ℝ := (s.a i,s.b i)

theorem pair766 {i j : D} (h : i < j) :
    s.pair i j = rawBetween (interval766 s i) (interval766 s j) :=
  raw766 (s.width i) (s.sep h) (s.width j)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shift766
#print axioms Erdos366.Skeleton.Neutral.raw766
#print axioms Erdos366.Skeleton.Neutral.interval766
#print axioms Erdos366.Skeleton.Neutral.pair766
