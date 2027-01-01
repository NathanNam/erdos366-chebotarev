import DilBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open DirichletCharacter Corr
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- For a nonprincipal character of prime modulus the primitive L-function
is holomorphic and nonzero at one, so the signed logarithmic derivative is regular. -/
theorem nonprincipal_log {M : ℕ} [NeZero M] (hm : M.Prime)
    (χ : DirichletCharacter ℂ M) (hn : χ ≠ 1) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    _root_.AnalyticAt ℂ (fun z => -logDeriv (LFunction χ.primitiveCharacter) z) 1 := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hχ : χ.primitiveCharacter ≠ 1 := by
    rw [ne_eq,eq_one_iff_conductor_eq_one,
      (isPrimitive_def _).mp χ.primitiveCharacter_isPrimitive,char_conductor_prime hm χ hn]
    exact hm.ne_one
  have hd : DifferentiableOn ℂ (LFunction χ.primitiveCharacter) Set.univ :=
    fun z _ => (differentiableAt_LFunction _ z (.inr hχ)).differentiableWithinAt
  have ha := hd.analyticOnNhd isOpen_univ 1 (Set.mem_univ _)
  have hnz : LFunction χ.primitiveCharacter 1 ≠ 0 :=
    χ.primitiveCharacter.LFunction_ne_zero_of_one_le_re (.inl hχ) (by norm_num)
  exact (ha.deriv.div ha hnz).neg

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms nonprincipal_log
