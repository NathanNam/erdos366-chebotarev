import PlanPsiValue
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Complex Filter MeasureTheory Set
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open DirichletCharacter

theorem psi_primitive_sign {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    χ.primitiveCharacter (-1) = χ (-1) := by
  simpa only [Int.cast_neg,Int.cast_one] using
    χ.primitiveCharacter_apply_of_isCoprime (a := (-1:ℤ)) isCoprime_one_left.neg_left

theorem psi_primitive_shift {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    ∃ e : ℂ, (∀ s, χ.primitiveCharacter.gammaFactor s = Gammaℝ (s+e)) ∧
      ((e=0 ∧ ((χ (-1)).re:ℂ)=1) ∨ (e=1 ∧ ((χ (-1)).re:ℂ)= -1)) := by
  rw [← psi_primitive_sign χ]
  rcases χ.primitiveCharacter.even_or_odd with he|ho
  · refine ⟨0,fun s => ?_,Or.inl ⟨rfl,?_⟩⟩
    · rw [he.gammaFactor_def,add_zero]
    · rw [show χ.primitiveCharacter (-1) = 1 from he,one_re,ofReal_one]
  · refine ⟨1,ho.gammaFactor_def,Or.inr ⟨rfl,?_⟩⟩
    rw [show χ.primitiveCharacter (-1) = -1 from ho,neg_re,one_re,ofReal_neg,ofReal_one]

theorem scalar_integrable {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (ξ : ℝ) :
    IntegrableOn (fun t => symbolAt (χ (-1)).re t ξ) (Ioi (0:ℝ)) := by
  obtain ⟨_,_,hp⟩ := psi_primitive_shift χ
  exact (psi_symbol_value ξ hp).1

theorem scalar_symbol {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (ξ : ℝ) :
    archSymbol χ.primitiveCharacter ξ =
      (Real.log χ.conductor - (Real.eulerMascheroniConstant + Real.log (2*Real.pi)) +
        (∫ t in Ioi (0:ℝ), symbolAt (χ (-1)).re t ξ)) / 2 := by
  obtain ⟨e,he,hp⟩ := psi_primitive_shift χ
  have hs : 0 < (center ξ + e).re := by
    rcases hp with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num [center]
  rw [psi_symbol _ _ ξ _ he hs, (psi_symbol_value ξ hp).2,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) Real.pi_ne_zero]
  ring


#print axioms psi_primitive_sign
#print axioms psi_primitive_shift
#print axioms scalar_integrable
#print axioms scalar_symbol

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
