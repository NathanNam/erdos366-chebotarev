import TailConvKernel

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

open scoped LSeries.notation

theorem conv_mellin [NeZero M] (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) {s : ℂ} (hs : 1 < s.re)
    (hf : MellinConvergent (fun v => coeff χ (tableSample (fullPulse d) v)) (-s)) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    MellinConvergent (fun v => coeff χ (fun b => H d b v)) (-s) ∧
    mellin (fun v => coeff χ (fun b => H d b v)) (-s) =
      -(logDeriv (DirichletCharacter.LFunction χ.primitiveCharacter) s) *
      mellin (fun v => coeff χ (tableSample (fullPulse d) v)) (-s) := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let a : ℕ → ℂ := ↗χ.primitiveCharacter * ↗Λ
  have h0 : a 0 = 0 := by simp [a]
  have hoff (v : ℝ) (hv : 0 < v) (h : v < 1) : coeff χ (tableSample (fullPulse d) v) = 0 := by
    have he (b : ℕ) := (small_pulse d b).2 v hv h
    simp [coeff,tableSample,he]
  have he (v : ℝ) (hv : 0 < v) :
      coeff χ (fun b => H d b v) = ∑ n ∈ range (⌊v⌋₊+1),
        a n * coeff χ (tableSample (fullPulse d) (v/n)) := by
    rw [progression_coeff hm hl χ d hv,convolution]
    apply sum_congr rfl
    intro n _
    rw [mul_comm (Λ n:ℂ)]
    rfl
  have ha : LSeriesSummable a s := χ.primitiveCharacter.LSeriesSummable_twist_vonMangoldt hs
  obtain ⟨hi,hm'⟩ := LSeries_mellin h0 hoff he ha hf
  refine ⟨hi,hm'.trans ?_⟩
  congr 1
  rw [logDeriv_apply,DirichletCharacter.deriv_LFunction_eq_deriv_LSeries _ hs,
    DirichletCharacter.LFunction_eq_LSeries _ hs,← neg_div]
  exact χ.primitiveCharacter.LSeries_twist_vonMangoldt_eq hs

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms conv_mellin
