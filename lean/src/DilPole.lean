import DilBalance
import DilMoment
import DilRegular
import DilTest
import DilPrincipal

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} [NeZero M]

def principalTop (d : Pulse M) (s : ℕ → ℝ → Prop) (η : ℝ) :=
  zetaNumerator η (fun z => mellin (gridCoeff (1 : DirichletCharacter ℂ M) s) (-z))
    (normWave (pulseShift (1 : DirichletCharacter ℂ M) d))

theorem principal_top_eq (hm : M.Prime) (hl : 2 < M) (d : Pulse M) (s : ℕ → ℝ → Prop)
    (η : ℝ) {z : ℂ} (hr : 1 < z.re) (hu : z.re < 2) :
    Complex.exp (η*z^2)*rightProduct 1 d s z = principalTop d s η z / (z-1)^2 := by
  obtain ⟨C,hp⟩ := pulse_good hm hl 1 d
  have hw := normWave_eq hp (upper_zero hl 1 d) hr hu
  have hn : z ≠ 1 := by intro h; simp [h] at hr
  have h1 := sub_ne_zero.mpr hn
  let : NeZero (1 : DirichletCharacter ℂ M).conductor :=
    ⟨(1 : DirichletCharacter ℂ M).conductor_ne_zero⟩
  have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ M).primitiveCharacter =
      riemannZeta := principal_log
  rw [principalTop,zetaNumerator_off _ _ _ hn,hw,mul_div_cancel_left₀ _ h1]
  simp only [rightProduct,hL]
  ring

theorem principal_top_jet (hm : M.Prime) (hl : 2 < M) (d : Pulse M) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) (η : ℝ) :
    _root_.AnalyticAt ℂ (principalTop d s η) 1 ∧
    HasDerivAt (principalTop d s η) (poleCost d s η : ℂ) 1 := by
  let p := pulseShift (1 : DirichletCharacter ℂ M) d
  obtain ⟨C,hp⟩ := pulse_good hm hl 1 d
  have hz := upper_zero hl 1 d
  have ha := regWave_analytic hp hz (z:=1) (by norm_num)
  have hi : MellinConvergent (upperPrim p) (-1) := by
    simpa only [show (1:ℂ)-2 = -1 by norm_num] using
      (upper_regular hp hz (z:=1) (by norm_num)).1
  have hx : regularWave p 1 = (pulseB d:ℂ) := by
    unfold regularWave p
    rw [show (1:ℂ)-2 = -1 by norm_num,upper_moment hm hl d hi hz]
    ring
  have hh : HasDerivAt (normWave p) (pulseB d:ℂ) 1 := by
    apply ((((hasDerivAt_id' (1:ℂ)).sub_const 1).mul
      ha.differentiableAt.hasDerivAt).add_const (prim p 1)).congr_deriv
    simp only [sub_self,zero_mul,one_mul,add_zero]
    exact hx
  have hμ : normWave p 1 = -(1/2:ℂ) := by
    simp [normWave,p,shift_at_one hm hl,neg_div]
  constructor
  · exact zetaNumerator_analytic η (grid_analytic 1 s hg 1)
      (((analyticAt_id.sub analyticAt_const).mul ha).add analyticAt_const)
  · apply (zetaNumerator_deriv η (grid_deriv_one hm s hg) hh hμ).congr_deriv
    rw [grid_one hm s hg,poleCost,Complex.ofReal_mul,Complex.ofReal_exp]
    push_cast
    ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms principalTop
#print axioms principal_top_eq
#print axioms principal_top_jet
