import SK784End
import SK766End
import SK778End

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


open Finset Real MeasureTheory Erdos366.Register
set_option maxHeartbeats 2600000

def weighted786 (t s : ℝ) := s * log (s+t)

theorem integral786 {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    (∫ u in a..b, ∫ v in c..d, (1 : ℝ)/(v-u)) =
      change778 (weighted786 0) (c-b) (b-a) (d-c) := by
  have h : (∫ u in a..b, ∫ v in c..d, (1 : ℝ)/(v-u)) =
      ∫ u in a..b, log (d-u) - log (c-u) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab.le
    intro u hu
    have hc := sub_pos.mpr (hu.2.trans_le hbc)
    have hd := sub_pos.mpr (hu.2.trans (hbc.trans_lt hcd))
    exact (intervalIntegral.integral_comp_sub_right (a:=c) (b:=d)
      (fun v : ℝ => 1 / v) u).trans ((integral_one_div_of_pos hc hd).trans (log_div hd.ne' hc.ne'))
  rw [h,intervalIntegral.integral_sub (shift766 a b d) (shift766 a b c),
    intervalIntegral.integral_comp_sub_left log d,intervalIntegral.integral_comp_sub_left log c,
    integral_log,integral_log,change778,
    show c-b+(b-a)=c-a by ring,show c-b+(d-c)=d-b by ring,show c-a+(d-c)=d-a by ring]
  simp only [weighted786,add_zero]
  ring

theorem difference786 (t w p q : ℝ) :
    change778 (weighted786 0) w p q - change778 (weighted786 t) w p q =
      t^2 * change778 (loss777 t) w p q := by
  by_cases h : t = 0
  · simp [h]
  simp only [change778,weighted786,loss777,add_zero]
  field_simp
  ring

theorem interaction786 {k : ℕ} (s : Spacing.Data k) {i j : Fin k} (h : i < j) (t : ℝ) :
    s.pair i j - change778 (weighted786 t) (s.a j - s.b i) (s.m i) (s.m j) =
      t^2 * change778 (loss777 t) (s.a j - s.b i) (s.m i) (s.m j) := by
  rw [Spacing.Data.pair,integral786 (s.width i) (order784 s h) (s.width j)]
  exact difference786 ..

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weighted786
#print axioms Erdos366.Skeleton.Neutral.integral786
#print axioms Erdos366.Skeleton.Neutral.difference786
#print axioms Erdos366.Skeleton.Neutral.interaction786
