import PlanOrthSum

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {M : ℕ}

theorem char_reflect_sum (M : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ Ico 1 M, f b) = ∑ b ∈ Ico 1 M, f (M-b) := by
  refine sum_nbij' (fun i => M-i) (fun i => M-i) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_Ico]; intros; omega
  · simp only [mem_Ico]; intros; omega
  · simp only [mem_Ico]; intros; omega
  · simp only [mem_Ico]; intros; omega
  · intro i hi
    rw [Nat.sub_sub_self (mem_Ico.mp hi).2.le]

theorem charAvg_neg (χ : DirichletCharacter ℂ M) (p : ℕ → ℕ → ℝ) :
    (χ (-1)).re * charAvg χ p = charAvg χ (fun a b => p a (M-b)) := by
  unfold charAvg
  rw [← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [mul_sum, char_reflect_sum M (fun b =>
    (χ (-1)).re * ((conj (χ (a : ZMod M)) * χ (b : ZMod M)).re * p a b))]
  apply sum_congr rfl
  intro b hb
  rw [Nat.cast_sub (mem_Ico.mp hb).2.le, ZMod.natCast_self, zero_sub]
  rcases χ.even_or_odd with he|ho
  · rw [show χ (-1) = 1 from he, he.eval_neg, Complex.one_re, one_mul]
  · rw [show χ (-1) = -1 from ho, ho.eval_neg]
    simp only [Complex.neg_re, Complex.one_re, one_mul, mul_neg, neg_mul, neg_neg]

variable [NeZero M]

theorem charAvg_sign (hm : M.Prime) (p : ℕ → ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ M, (χ (-1)).re * charAvg χ p) =
      avg M (fun a => p a (M-a)) := by
  simp_rw [charAvg_neg]
  exact charAvg_sum hm (fun a b => p a (M-b))

theorem charAvg_sign' (hm : M.Prime) (p : ℕ → ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ M, (χ (-1)).re * charAvg χ p) =
      avg M (fun a => p (M-a) a) := by
  rw [charAvg_sign hm, avg, avg, char_reflect_sum M (fun a => p a (M-a))]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [Nat.sub_sub_self (mem_Ico.mp ha).2.le]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms char_reflect_sum
#print axioms charAvg_neg
#print axioms charAvg_sign
#print axioms charAvg_sign'
