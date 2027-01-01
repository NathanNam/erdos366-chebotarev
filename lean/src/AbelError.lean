import AbelCenter
import AbelCoeff

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open scoped ComplexConjugate
variable {M : ℕ}

theorem err_cut (hm : M.Prime) (hl : 2 < M)
    (χ : DirichletCharacter ℂ M) (d : Pulse M) (t : ℝ) :
    errMellin χ d t = mellin (clipped (errFunction χ d)) (-(center t)) +
      slopeCoeff χ d / (center t-1) := by
  have hh := (err_regular hm hl χ d (s:=center t) (by norm_num [center])).1
  simp_rw [err_coeff] at hh
  have he : errFunction χ d = (fun v => responseCoeff χ d v - slopeCoeff χ d * (v:ℂ)) :=
    funext (err_coeff χ d)
  rw [err_mellin,he]
  exact pole_low (by norm_num [center]) (resp_zero hl χ d) hh

def errLift (χ : DirichletCharacter ℂ M) (d : Pulse M) (K z : ℂ) :=
  poleWave (errFunction χ d) K z - (z-1) * (conj (slopeCoeff χ d) * z⁻¹)

theorem err_extension (hm : M.Prime) (hl : 2 < M)
    (χ : DirichletCharacter ℂ M) (d : Pulse M) {K : ℂ} (h : MeansTo (errFunction χ d) K) :
    DifferentiableOn ℂ (errLift χ d K) strip ∧ tempered (errLift χ d K) ∧
      ∀ t : ℝ, errLift χ d K (center t) = (center t - 1) * conj (errMellin χ d t) := by
  obtain ⟨hd,ht⟩ := pole_good h
  have hu : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) strip := by
    apply differentiableOn_id.inv
    intro z hz
    change z ≠ 0
    intro h0
    have hw := hz.1
    norm_num [h0] at hw
  refine ⟨hd.sub ((differentiableOn_id.sub (differentiableOn_const 1)).mul
    ((differentiableOn_const _).mul hu)),ht.sub
    ((tempered_id.sub (tempered_const 1)).mul ((tempered_const _).mul temp_inverse)),?_⟩
  intro t
  have hi := (err_regular hm hl χ d (s:=center t) (by norm_num [center])).1
  rw [errLift,pole_at h t hi,err_cut hm hl χ d,map_add,map_div₀,map_sub,center_star,map_one,
    show 1-center t-1 = -center t by ring,div_neg,div_eq_mul_inv]
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms err_cut
#print axioms errLift
#print axioms err_extension
