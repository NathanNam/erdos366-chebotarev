import ProgCharUnit

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh} {X Y : Profile ℕ}

variable [NeZero M]

/-- The primitive character attached to the principal component is one
even at multiples of the prime modulus. -/
theorem primitive_principal (q : ℕ) :
    (1 : DirichletCharacter ℂ M).primitiveCharacter
      (q : ZMod (1 : DirichletCharacter ℂ M).conductor) = 1 := by
  rw [DirichletCharacter.primitiveCharacter_one]
  apply MulChar.one_apply
  rw [ZMod.isUnit_iff_coprime,DirichletCharacter.conductor_one]
  simp

theorem primitive_exceptional (hm : M.Prime) (χ : DirichletCharacter ℂ M)
    (hn : χ ≠ 1) {q : ℕ} (hq : M ∣ q) :
    χ.primitiveCharacter (q : ZMod χ.conductor) = 0 := by
  apply MulChar.map_nonunit
  rw [ZMod.isUnit_iff_coprime,char_conductor_prime hm χ hn,Nat.coprime_comm,hm.coprime_iff_not_dvd]
  exact not_not.mpr hq

/-- Character projection turns the inverse-label action into multiplication
by the primitive character, including the exceptional prime. -/
theorem column_coeff (hm : M.Prime) (χ : DirichletCharacter ℂ M) (q : ℕ) (x : ℕ → ℝ) :
    coeff χ (fun b => column M q b x) = χ.primitiveCharacter (q : ZMod χ.conductor) * coeff χ x := by
  by_cases hq : M ∣ q
  · simp only [column,ite_eq_left hq]
    by_cases hn : χ = 1
    · subst χ
      rw [primitive_principal,one_mul,coeff_principal hm,coeff_principal hm,avg_flat hm]
    · rw [primitive_exceptional hm χ hn hq,zero_mul,coeff_const_zero hm χ hn]
  · rw [primitive_unit hm χ hq,unit_coeff hm χ hq]

#check column_coeff

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms primitive_principal
#print axioms primitive_exceptional
#print axioms column_coeff
