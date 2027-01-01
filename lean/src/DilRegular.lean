import DilUpper
import DilMin

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Set
variable {p : ℝ → ℂ} {C : ℝ} {z : ℂ}

def regularWave (p : ℝ → ℂ) (z : ℂ) :=
  (2-z) * mellin (upperPrim p) (z-2)

def normWave (p : ℝ → ℂ) (z : ℂ) := (z-1)*regularWave p z + prim p 1

theorem regWave_analytic (hp : GoodShift p C)
    (hz : ∀ x : ℝ, 0 < x → x < 1 → upperPrim p x = 0) (hu : z.re < 2) :
    _root_.AnalyticAt ℂ (regularWave p) z := by
  have hd : DifferentiableOn ℂ (regularWave p) {u : ℂ | u.re < 2} := by
    intro w hw
    have ha := (upper_regular hp hz (show w.re < 2 from hw)).2
    exact ((differentiableAt_const (2:ℂ) |>.sub differentiableAt_id).mul
      (ha.comp w (differentiableAt_id.sub_const (2:ℂ)))).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt Complex.continuous_re continuous_const) z hu

theorem normWave_eq (hp : GoodShift p C)
    (hz : ∀ x : ℝ, 0 < x → x < 1 → upperPrim p x = 0) (hl : 1 < z.re) (hu : z.re < 2) :
    normWave p z = (z-1)*reflected p z := by
  have hm := min_mellin hl hu
  have hc := hasMellin_const_smul hm.1 (prim p 1)
  have he := (hasMellin_add (upper_regular hp hz hu).1 hc.1).2
  rw [hc.2,hm.2,smul_eq_mul] at he
  have hh : mellin (prim p) (z-2) = mellin (upperPrim p) (z-2) +
      prim p 1 * (1/((z-1)*(2-z))) := by
    refine (pole_congr _ ?_).trans he
    intro v _ _
    simp only [upperPrim,smul_eq_mul]
    ring
  have h1 : z-1 ≠ 0 := sub_ne_zero.mpr (by intro h; simp [h] at hl)
  have h2 : 2-z ≠ 0 := sub_ne_zero.mpr (by intro h; simp [← h] at hu)
  rw [normWave,regularWave,reflected,hh]
  field_simp

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms regularWave
#print axioms normWave
#print axioms regWave_analytic
#print axioms normWave_eq
