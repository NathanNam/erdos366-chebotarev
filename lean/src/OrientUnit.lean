import CarryShift

/-! Prime-to-p roots of unity stay apart in the p-adic metric.
The geometric sum gives a direct contradiction if two were closer. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal.Jets Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {p : Nat.Primes} {M a b : ℕ}

theorem other_prime_unit (hm : M.Prime) (hp : p.val ≠ M) : ‖(M : ℂ_[p])‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p])]
  exact (PadicComplex.norm_extends' p (M : ℚ_[p])).trans
    (Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes p.prop hm).mpr hp))

theorem separated_unit {v : ℂ_[p]} (hv : ‖v‖ = 1) (hm : ‖(M : ℂ_[p])‖ = 1)
    (hp : v ^ M = 1) (hne : v ≠ 1) : 1 ≤ ‖v - 1‖ := by
  by_contra! h
  have ht (i : ℕ) : ‖v ^ i - 1‖ < 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,show v^i * v - 1 = (v^i-1)*v + (v-1) by ring]
      apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      rw [norm_mul,hv,mul_one]
      exact max_lt ih h
  have hsum (n : ℕ) : ‖∑ i ∈ range n, (v ^ i - 1)‖ < 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ih (ht n))
  have hz : ∑ i ∈ range M, v ^ i = 0 := by
    have hmul := geom_sum_mul v M
    rw [hp,sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)
  have hbad := hsum M
  rw [sum_sub_distrib,hz,zero_sub,norm_neg,sum_const,card_range,nsmul_eq_mul,mul_one,hm] at hbad
  exact lt_irrefl _ hbad

theorem root_distance {w : ℂ_[p]} (hm : M.Prime) (hp : p.val ≠ M)
    (hw : IsPrimitiveRoot w M) (hne : ¬ a ≡ b [MOD M]) : ‖w^a - w^b‖ = 1 := by
  have hf : IsOfFinOrder w := isOfFinOrder_iff_pow_eq_one.mpr ⟨M,hm.pos,hw.pow_eq_one⟩
  have hn : ‖w‖ = 1 := hf.norm_eq_one
  have hb : w^b ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_pow,hn,one_pow]; exact one_ne_zero)
  have hd : w^a / w^b ≠ 1 := by
    intro h
    apply hne
    rw [hw.eq_orderOf]
    exact hf.pow_eq_pow_iff_modEq.mp ((div_eq_one_iff_eq hb).mp h)
  have hv : ‖w^a / w^b‖ = 1 := by rw [norm_div,norm_pow,norm_pow,hn,one_pow,one_pow,div_one]
  have ht : (w^a / w^b)^M = 1 := by
    rw [div_pow,pow_right_comm w a M,pow_right_comm w b M,hw.pow_eq_one,one_pow,one_pow,div_one]
  apply le_antisymm
  · rw [sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg,norm_pow,norm_pow,hn,one_pow,one_pow,max_self]
  · have lo := separated_unit hv (other_prime_unit hm hp) ht hd
    rw [div_sub_one hb,norm_div,norm_pow,hn,one_pow,div_one] at lo
    exact lo

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms other_prime_unit
#print axioms separated_unit
#print axioms root_distance
