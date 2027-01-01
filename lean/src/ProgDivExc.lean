import ProgBack

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

/-- The finite exponent range already reaches a vanishing floor at the last endpoint. -/
theorem exception_vanish {M : ℕ} {D : Mesh} (hm : M.Prime) (h : D.z 0 = 1)
    {A : ℕ} (ha : (A:ℝ) < D.z D.N) : A/M^(D.M+1) = 0 := by
  have hc := D.covers
  rw [h,one_mul] at hc
  have hA : A < 2^D.M := by exact_mod_cast ha.trans_le hc
  apply Nat.div_eq_of_lt
  exact hA.trans_le ((Nat.pow_le_pow_left hm.two_le _).trans
    (Nat.pow_le_pow_right hm.pos (Nat.le_succ _)))

/-- Only the powers of M contribute to this column. The two floors telescope. -/
theorem exception_sum {M : ℕ} {D : Mesh} (hm : M.Prime) (h : D.z 0 = 1)
    {A : ℕ} (ha : (A:ℝ) < D.z D.N) :
    meshSum M D (fun q => if M ∣ q then ((A/q : ℕ):ℝ) - ((A/q/M : ℕ):ℝ) else 0) =
      Real.log M * ((A/M : ℕ):ℝ) := by
  let m : Nat.Primes := ⟨M,hm⟩
  have hs : m ∈ contributing M D := (contributing_iff M D m).mpr (Or.inl rfl)
  have ht (r : ℕ) : A/M^(r+1)/M = A/M^(r+1+1) := by
    rw [Nat.div_div_eq_div_mul,← pow_succ]
  unfold meshSum
  rw [sum_eq_single_of_mem m hs]
  · have hdiv (r : ℕ) : M ∣ M^(r+1) := dvd_pow_self M (Nat.succ_ne_zero r)
    simp only [show m.val = M from rfl,hdiv,ite_true,ht]
    rw [sum_range_sub' (fun r => ((A/M^(r+1) : ℕ):ℝ))]
    rw [exception_vanish hm h ha,Nat.cast_zero,sub_zero,pow_one]
  · intro p _ hp
    have hne : p.val ≠ M := fun he => hp (Subtype.ext he)
    simp only [power_dvd hm p, ite_eq_right hne,sum_const_zero,mul_zero]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms exception_vanish
#print axioms exception_sum
