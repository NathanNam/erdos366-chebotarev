import SK260Hom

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


open Finset

theorem vanish387 {q t : ℝ} {r s : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hs : 0 ≤ s) (hs' : s < 1) :
    Tendsto (fun n : ℕ => terminal259 (q*r^n) (t*s^n)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul q).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hs hs').const_mul t)
  simpa only [terminal259,mul_zero,add_zero,zero_mul,zero_div] using
    (h.mul_const (1-Real.eulerMascheroniConstant)).div_const 2

theorem small387 (B C : Band) (q t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |terminal259 (q*Sensor.ratio B ^ n) (t*Sensor.ratio C ^ n)| < ε := by
  have h := vanish387 (q:=q) (t:=t) (Sensor.ratio_pos B).le (Sensor.ratio_lt B)
    (Sensor.ratio_pos C).le (Sensor.ratio_lt C)
  simpa only [abs_zero] using h.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < ε by simpa))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.vanish387
#print axioms Erdos366.Skeleton.Neutral.small387
