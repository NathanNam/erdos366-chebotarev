import DilZeta

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- Here H is the reflected transform after multiplication by s−1. The
second factor s−1 is already incorporated in zetaFactor. -/
def zetaNumerator (η : ℝ) (G H : ℂ → ℂ) (s : ℂ) : ℂ :=
  Complex.exp (η * s^2) * zetaFactor s * G s * H s

theorem zetaNumerator_off (η : ℝ) (G H : ℂ → ℂ) {s : ℂ} (hs : s ≠ 1) :
    zetaNumerator η G H s / (s-1)^2 =
    Complex.exp (η * s^2) * (-logDeriv riemannZeta s) * G s * (H s / (s-1)) := by
  have h := sub_ne_zero.mpr hs
  rw [zetaNumerator,zetaFactor_off hs]
  field_simp

theorem zetaNumerator_analytic (η : ℝ) {G H : ℂ → ℂ}
    (hg : _root_.AnalyticAt ℂ G 1) (hh : _root_.AnalyticAt ℂ H 1) :
    _root_.AnalyticAt ℂ (zetaNumerator η G H) 1 := by
  have hw : _root_.AnalyticAt ℂ (fun s : ℂ => Complex.exp (η * s^2)) 1 :=
    (analyticAt_const.mul (analyticAt_id.pow 2)).cexp'
  exact ((hw.mul zetaFactor_analytic).mul hg).mul hh

/-- Coefficient of the simple pole of the normalized double-pole expression.
The hypotheses encode only the values and derivatives at 1. -/
theorem zetaNumerator_deriv (η : ℝ) {G H : ℂ → ℂ} {μ c g : ℂ}
    (hg : HasDerivAt G g 1) (hh : HasDerivAt H c 1) (hμ : H 1 = -μ) :
    HasDerivAt (zetaNumerator η G H)
      (Complex.exp η * (G 1 * c - μ * (g - Real.eulerMascheroniConstant * G 1) -
        2 * η * μ * G 1)) 1 := by
  have hw := (((hasDerivAt_id' (1:ℂ)).pow 2).const_mul (η:ℂ)).cexp
  apply (((hw.mul zetaFactor_deriv).mul hg).mul hh).congr_deriv
  simp only [Pi.mul_apply, Pi.pow_apply, one_pow, mul_one, zetaFactor_one, hμ, Nat.cast_ofNat]
  ring

theorem zetaNumerator_limit {G H : ℂ → ℂ} {μ c g : ℂ}
    (hg : HasDerivAt G g 1) (hh : HasDerivAt H c 1) (hμ : H 1 = -μ) :
    Tendsto (fun η : ℝ => deriv (zetaNumerator η G H) 1) (𝓝 0)
      (𝓝 (G 1 * c - μ * (g - Real.eulerMascheroniConstant * G 1))) := by
  simp_rw [fun η => (zetaNumerator_deriv η hg hh hμ).deriv]
  have hc : Continuous (fun η : ℝ =>
      Complex.exp η * (G 1 * c - μ * (g - Real.eulerMascheroniConstant * G 1) -
        2 * η * μ * G 1)) := by fun_prop
  simpa using hc.tendsto 0

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms zetaNumerator
#print axioms zetaNumerator_off
#print axioms zetaNumerator_analytic
#print axioms zetaNumerator_deriv
#print axioms zetaNumerator_limit
