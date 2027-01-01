import SieveGain
import FactorEnd

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OAI.NumberTheory.Beal.Spectral Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {p : Nat.Primes} {t w z : PadicAlgCl p.val} {q g : ℝ}

/-- Conjugation of the cyclotomic root compensates for inversion of z. -/
private theorem row_flip (hz : z ≠ 0) (w : PadicAlgCl p.val) :
    hex.row (-w-1) z⁻¹ = (-z⁻¹) • hex.row w z := by
  funext i
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · simp only [row_zero,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  · simp only [row_one,vel,e,Nat.cast_one,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring

/-- Both norms in the correction acquire exactly the same factor. -/
private theorem corr_flip (hz : z ≠ 0) (hne : z ≠ 1) (w : PadicAlgCl p.val) :
    hex.corr (-w-1) z⁻¹ = hex.corr w z := by
  have hn := norm_pos_iff.mpr hz
  have hn' : 0 < ‖z‖⁻¹ := by positivity
  have hu : max 1 ‖z⁻¹‖ = ‖z‖⁻¹ * max 1 ‖z‖ := by
    rw [norm_inv,mul_max_of_nonneg _ _ hn'.le,mul_one,inv_mul_cancel₀ hn.ne',max_comm]
  have hm : 0 < max ‖hex.row w z 0‖ ‖hex.row w z 1‖ :=
    lt_max_of_lt_left (by rw [row_zero]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  rw [corr,corr,hu,row_flip hz,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      norm_mul,norm_mul,norm_neg,norm_inv,← mul_max_of_nonneg _ _ hn'.le,
      log_mul hn'.ne' (by positivity),log_mul hn'.ne' hm.ne']
  ring

/-- Reuse a flag from the reciprocal point. The norm assumption is needed
    only for transport of the last, null-flag condition at a tame prime. -/
theorem reverse (h : Ready hex p q t⁻¹ g) (ht : ‖t‖ = 1 ∨ p.val=3) :
    Ready hex p q t g := by
  intro hq w z hw he h0 h1 h2
  have hz : z ≠ 0 := by
    intro e0
    apply h0
    simpa [e0,Shape.n] using he.symm
  have hne : z ≠ 1 := by
    intro e1
    apply h1
    simpa [e1] using he.symm
  have hw' : hex.Root (-w-1) := by
    simp only [Root,e,Nat.cast_one] at hw ⊢
    linear_combination hw
  have h2' : t⁻¹ ≠ -1 := by
    intro e2
    apply h2
    simpa using congrArg Inv.inv e2
  obtain ⟨hc,F,hfit,hcred,hcross,hnull⟩ :=
    h hq (-w-1) z⁻¹ hw' (by rw [inv_pow,he]) (inv_ne_zero h0)
      (fun h' => h1 (inv_eq_one.mp h')) h2'
  rw [corr_flip hz hne] at hc hcred
  have hscale : -z⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz)
  rw [Flag.FitsLocal,row_flip hz,Flag.pivot_smul,Flag.slope_smul _ _ hscale] at hfit
  refine ⟨hc,F,⟨right_ne_zero_of_mul hfit.1,hfit.2⟩,hcred,?_,?_⟩
  · intro hf
    have hx := hcross hf
    rw [row_flip hz,Flag.cross_smul] at hx
    exact right_ne_zero_of_mul hx
  · intro hp hsub hadd
    have hu := ht.resolve_right (show p.val ≠ 3 from hp)
    apply hnull hp
    · rw [show t⁻¹-1 = (1-t)/t by field_simp,norm_div,norm_sub_rev,hsub,hu,div_one]
    · rw [show t⁻¹+1 = (t+1)/t by field_simp; ring,norm_div,hadd,hu,div_one]

end
end Full366
#print axioms Full366.reverse
