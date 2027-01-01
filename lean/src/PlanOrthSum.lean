import PlanOrthBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {M a b : ℕ}

theorem char_unit (hm : M.Prime) (ha : a ∈ Ico 1 M) : IsUnit (a : ZMod M) := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hm.coprime_iff_not_dvd]
  exact Nat.not_dvd_of_pos_of_lt (mem_Ico.mp ha).1 (mem_Ico.mp ha).2

variable [NeZero M]

theorem char_delta (hm : M.Prime) (ha : a ∈ Ico 1 M) (hb : b ∈ Ico 1 M) :
    (∑ χ : DirichletCharacter ℂ M, (conj (χ (a : ZMod M)) * χ (b : ZMod M)).re) =
      if a = b then (M:ℝ)-1 else 0 := by
  have eq : (a : ZMod M) = (b : ZMod M) ↔ a = b := by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    simpa only [ZMod.val_natCast_of_lt (mem_Ico.mp ha).2,
      ZMod.val_natCast_of_lt (mem_Ico.mp hb).2] using congrArg ZMod.val h
  let : Fact M.Prime := ⟨hm⟩
  have hconj (χ : DirichletCharacter ℂ M) :
      conj (χ (a : ZMod M)) = χ (a : ZMod M)⁻¹ :=
    (MulChar.star_apply' χ a).trans (MulChar.inv_apply' χ a)
  simp_rw [hconj]
  rw [← Complex.re_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ (char_unit hm ha),
    if_congr eq rfl rfl, Nat.totient_prime hm]
  split_ifs <;> simp [Nat.cast_sub hm.pos]

theorem charAvg_sum (hm : M.Prime) (p : ℕ → ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ M, charAvg χ p) = avg M (fun a => p a a) := by
  have hM : 1 < (M:ℝ) := by exact_mod_cast hm.one_lt
  have hne := (sub_pos.mpr hM).ne'
  unfold charAvg avg
  rw [← sum_div, sum_comm]
  have hs : (∑ a ∈ Ico 1 M, ∑ χ : DirichletCharacter ℂ M, ∑ b ∈ Ico 1 M,
      (conj (χ (a : ZMod M)) * χ (b : ZMod M)).re * p a b) =
      ((M:ℝ)-1) * ∑ a ∈ Ico 1 M, p a a := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [sum_comm, sum_eq_single_of_mem a ha]
    · rw [← sum_mul, char_delta hm ha ha, ite_eq_left rfl]
    · intro b hb h
      rw [← sum_mul, char_delta hm ha hb, ite_eq_right (Ne.symm h), zero_mul]
  rw [hs]
  field_simp

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms char_unit
#print axioms char_delta
#print axioms charAvg_sum
