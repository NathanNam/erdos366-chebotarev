import DilRegular
import DilTest
import DilNonprincipal
import DilLine

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} [NeZero M]

def offProduct (χ : DirichletCharacter ℂ M) (d : Pulse M) (s : ℕ → ℝ → Prop) (η : ℝ) (z : ℂ) :=
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  Complex.exp (η*z^2) * (-(logDeriv (DirichletCharacter.LFunction χ.primitiveCharacter) z) *
    (mellin (gridCoeff χ s) (-z) * regularWave (pulseShift χ d) z))

theorem off_product_at_one (hm : M.Prime) (hl : 2 < M)
    (χ : DirichletCharacter ℂ M) (hn : χ ≠ 1) (d : Pulse M)
    (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) (η : ℝ) :
    _root_.AnalyticAt ℂ (offProduct χ d s η) 1 ∧
    ∀ z : ℂ, 1 < z.re → z.re < 2 →
      Complex.exp (η*z^2) * rightProduct χ d s z = offProduct χ d s η z := by
  obtain ⟨C,hp⟩ := pulse_good hm hl χ d
  have hz := upper_zero hl χ d
  have hw : _root_.AnalyticAt ℂ (fun z : ℂ => Complex.exp (η * z^2)) 1 :=
    (analyticAt_const.mul (analyticAt_id.pow 2)).cexp'
  constructor
  · exact hw.mul ((nonprincipal_log hm χ hn).mul
      ((grid_analytic χ s hg 1).mul (regWave_analytic hp hz (by norm_num))))
  · intro z hr hu
    have he := normWave_eq hp hz hr hu
    rw [normWave,shift_at_one hm hl,ite_eq_right hn,add_zero] at he
    have h : z-1 ≠ 0 := sub_ne_zero.mpr (by intro h; simp [h] at hr)
    simp only [offProduct,rightProduct,mul_left_cancel₀ h he]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms offProduct
#print axioms off_product_at_one
