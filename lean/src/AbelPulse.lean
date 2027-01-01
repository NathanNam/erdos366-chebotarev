import AbelCoeff
import AbelPrimitive

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open scoped ComplexConjugate
variable {M : ℕ}

theorem pul_clip (χ : DirichletCharacter ℂ M) (d : Pulse M) :
    clipped (pulFunction χ d) = pulFunction χ d := by
  funext v
  by_cases hv : 1 ≤ v
  · simp [clipped,hv]
  · simp [clipped,hv,pulFunction,coeff,tableSample,fullPulse,pulseTable,truncatedAt,Set.mem_Ico]

theorem pul_at_one (hl : 2 < M) (χ : DirichletCharacter ℂ M) (d : Pulse M) :
    prim (pulseShift χ d) 1 = -conj (pulMean χ) := by
  rw [(pulse_integral hl χ d zero_le_one).2]
  simp_rw [(label_below d _ zero_le_one le_rfl).2]
  simp only [pulMean,coeff,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,
    Complex.ofReal_ofNat,neg_div,mul_neg,sum_neg_distrib,map_neg]

theorem pul_prim (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) (x : ℝ) (hx : 0 < x) :
    prim (fluct (pulFunction χ d) (pulMean χ)) x = upperPrim (pulseShift χ d) x := by
  rcases lt_or_ge x 1 with h|h
  · rw [(fluct_low _ _ h.le).2,upper_zero hl χ d x hx h]
  obtain ⟨C,hp⟩ := pulse_good hm hl χ d
  rw [moment_upper_eq hp h,prim,← intervalIntegral.integral_add_adjacent_intervals
    ((pul_mean hm hl χ d).local_int 1)
    (((pul_mean hm hl χ d).local_int 1).symm.trans ((pul_mean hm hl χ d).local_int x))]
  have hz := (fluct_low (pulFunction χ d) (pulMean χ) (x:=1) le_rfl).2
  rw [prim] at hz
  rw [hz,zero_add]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le h] at ht
  simp only [fluct,clipped,ht.1,↓reduceIte,pulFunction,pulMean,coeff_diff,pulseShift]

theorem pulse_right_match (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) {z : ℂ} (hr : 1 < z.re) (hu : z.re < 3/2) :
    (z-1)*regPart (pulFunction χ d) (pulMean χ) z - conj (pulMean χ) =
      (z-1)*reflected (pulseShift χ d) z := by
  obtain ⟨C,hp⟩ := pulse_good hm hl χ d
  have he := normWave_eq hp (upper_zero hl χ d) hr (by linarith)
  have hw : regPart (pulFunction χ d) (pulMean χ) z = regularWave (pulseShift χ d) z := by
    unfold regPart regularWave
    rw [pole_congr (z-2) (fun x hx _ => pul_prim hm hl χ d x hx)]
  rw [hw,← he,normWave,pul_at_one hl,sub_eq_add_neg]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms pul_clip
#print axioms pul_at_one
#print axioms pul_prim
#print axioms pulse_right_match
