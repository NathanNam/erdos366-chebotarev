import SK1479End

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


open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

variable {N M : ℕ} {Y Z : ℝ}

theorem ratio1480 {y : ℝ} (hy : 0 < y) (h : ℝ) :
    sq1479 y h / y^2 =
      1 + 2*(h/y)^2 + (h/y)*sqrt (2+4*(h/y)^2) := by
  have he : 2+4*(h/y)^2 = (2*y^2+4*h^2)/y^2 := by
    field_simp
  rw [he,sqrt_div (by positivity),sqrt_sq hy.le]
  unfold sq1479
  field_simp

theorem residual1480 {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun y : ℝ => log (sq1479 y h) - 2*log y) atTop (𝓝 0) := by
  have ht : Tendsto (fun y : ℝ => h/y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  let p := fun x : ℝ => 1 + 2*x^2 + x*sqrt (2+4*x^2)
  have hp : Continuous p := by unfold p; fun_prop
  have hu : Tendsto (fun y : ℝ => log (p (h/y))) atTop (𝓝 0) := by
    have hv : p 0 ≠ 0 := by simp [p]
    simpa only [Function.comp_def,show p 0 = 1 by simp [p],log_one] using
      ((hp.continuousAt.tendsto.comp ht).log hv)
  apply hu.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  unfold p
  rw [← ratio1480 hy,log_div (root1479 hy hh).1.ne' (pow_pos hy 2).ne',log_pow]
  norm_num

theorem leading1480 (N : ℕ) :
    Tendsto (fun Y : ℝ => optimum1477 N Y - 2*log (sqrt (1+Y^2))) atTop (𝓝 0) := by
  have hu : Tendsto (fun Y : ℝ => 1+Y^2) atTop atTop :=
    tendsto_atTop_mono (fun Y => le_add_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num))
      (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  have ht : Tendsto (fun Y : ℝ => sqrt (1+Y^2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hu
  have he := (residual1480 (h:=((N-1:ℕ):ℝ)) (by positivity)).comp ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he ?_ ?_
  · intro Y
    have hp : 0 < 1+Y^2 := by positivity
    have hl := (bounds1477 N Y (M:=1) (Z:=1) one_pos one_pos).1
    have hlog := log_pow (sqrt (1+Y^2)) 2
    rw [sq_sqrt hp.le] at hlog
    push_cast at hlog
    exact sub_nonneg.mpr (hlog.ge.trans hl)
  · exact fun Y => sub_le_sub_right (one1479 N Y) _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ratio1480
#print axioms Erdos366.Skeleton.Neutral.residual1480
#print axioms Erdos366.Skeleton.Neutral.leading1480
