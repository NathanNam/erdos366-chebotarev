import AbelPsiExp

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open scoped ComplexConjugate

theorem psi_no_poles {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m:ℂ) := by
  intro he
  rw [he] at hz
  simp at hz
  exact (Nat.cast_nonneg m).not_gt hz

theorem psi_differentiable {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.digamma z := by
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} :=
    fun w hw => (Complex.differentiableAt_Gamma w (psi_no_poles hw)).differentiableWithinAt
  have ha := hd.analyticOnNhd ho z hz
  exact (ha.deriv.div ha (Complex.Gamma_ne_zero_of_re_pos hz)).differentiableAt

theorem psi_conj {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma (conj z) = conj (Complex.digamma z) := by
  have hh : psiExp (conj z) = fun u => conj (psiExp z u) := by
    funext u
    simp only [psiExp,map_div₀,map_sub,← Complex.exp_conj,map_neg,map_mul,
      Complex.conj_ofReal,map_one]
  have ht := (psi_exp_value (show 0 < (conj z).re from hz)).2
  rw [hh,integral_conj,(psi_exp_value hz).2,map_add,Complex.conj_ofReal] at ht
  exact (add_right_cancel ht).symm

/-- The shift e is 0 for even and 1 for odd parity. The even reflected
argument has been translated by 1 to remove the pole in the strip. -/
def archLift (c e z : ℂ) :=
  (z-1) * (c + (Complex.digamma ((z+e)/2) +
    Complex.digamma ((3-z-e)/2))/2) + (1-e)

theorem archLift_diff (c : ℂ) {e : ℂ} (he : e=0 ∨ e=1) :
    DifferentiableOn ℂ (archLift c e) strip := by
  intro z hz
  obtain ⟨hl,hr⟩ := hz
  have ha : 0 < ((z+e)/2).re := by
    rcases he with rfl|rfl <;> norm_num [Complex.div_ofNat_re] <;> linarith
  have hb : 0 < ((3-z-e)/2).re := by
    rcases he with rfl|rfl <;> norm_num [Complex.div_ofNat_re] <;> linarith
  have h₁ : DifferentiableAt ℂ (fun w => Complex.digamma ((w+e)/2)) z :=
    (psi_differentiable ha).comp z (show DifferentiableAt ℂ (fun w => (w+e)/2) z by fun_prop)
  have h₂ : DifferentiableAt ℂ (fun w => Complex.digamma ((3-w-e)/2)) z :=
    (psi_differentiable hb).comp z (show DifferentiableAt ℂ (fun w => (3-w-e)/2) z by fun_prop)
  apply DifferentiableAt.differentiableWithinAt
  unfold archLift
  fun_prop

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms psi_no_poles
#print axioms psi_differentiable
#print axioms psi_conj
#print axioms archLift
#print axioms archLift_diff
