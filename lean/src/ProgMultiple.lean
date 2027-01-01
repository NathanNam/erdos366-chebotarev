import ProgBack

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M q b B A n : ℕ}

theorem mult_interval (hq : 0 < q) :
    n ∈ Ioc (B/q) (A/q) ↔ q*n ∈ Ioc B A := by
  rw [mem_Ioc,mem_Ioc,Nat.div_lt_iff_lt_mul hq,Nat.le_div_iff_mul_le hq,mul_comm q n]

theorem scaled_class (hm : M.Prime) (hc : ¬ M ∣ q) (d : Pulse M)
    (hb : b ∈ Ico 1 M) (n : ℕ) :
    n % M = residue d (back M q b) ↔ (q*n) % M = residue d b := by
  have he : q*(d.a * back M q b) ≡ d.a*b [MOD M] := by
    rw [mul_left_comm]
    apply Nat.ModEq.mul_left
    show q * back M q b % M = b % M
    rw [forward_back hm hc hb,Nat.mod_eq_of_lt (mem_Ico.mp hb).2]
  change n ≡ d.a * back M q b [MOD M] ↔ q*n ≡ d.a*b [MOD M]
  exact ⟨fun h => (h.mul_left q).trans he, fun h =>
    Nat.ModEq.cancel_left_of_coprime (hm.coprime_iff_not_dvd.mpr hc) (h.trans he.symm)⟩

def divisorCount (M j B A q : ℕ) : ℝ :=
  ∑ n ∈ segment M j B A, if q ∣ n then (1:ℝ) else 0

theorem scaled_tally (hm : M.Prime) (hq : 0 < q) (hc : ¬ M ∣ q) (d : Pulse M)
    (hb : b ∈ Ico 1 M) (B A : ℕ) :
    tally M (residue d (back M q b)) (B/q) (A/q) = divisorCount M (residue d b) B A q := by
  rw [divisorCount,← sum_filter,sum_const,nsmul_eq_mul,mul_one,tally]
  congr 1
  apply card_bij (fun n _ => q*n)
  · intro n hn
    obtain ⟨hi,hj⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mult_interval hq).mp hi,
      (scaled_class hm hc d hb n).mp hj⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.mul_left_cancel hq h
  · intro m h
    obtain ⟨hi,⟨k,rfl⟩⟩ := mem_filter.mp h
    obtain ⟨hj,hk⟩ := mem_filter.mp hi
    exact ⟨k,mem_filter.mpr ⟨(mult_interval hq).mpr hj,
      (scaled_class hm hc d hb k).mpr hk⟩,rfl⟩

theorem exceptional_zero (hm : M.Prime) (hc : M ∣ q) (d : Pulse M)
    (hb : b ∈ Ico 1 M) (B A : ℕ) : divisorCount M (residue d b) B A q = 0 := by
  apply sum_eq_zero
  intro n hn
  apply ite_eq_right
  intro h
  have hz : d.a*b % M = 0 := (mem_filter.mp hn).2.symm.trans (Nat.mod_eq_zero_of_dvd (hc.trans h))
  exact (hm.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz)).elim
    (Nat.not_dvd_of_pos_of_lt d.positive d.below) (label_ok hb)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms mult_interval
#print axioms scaled_class
#print axioms divisorCount
#print axioms scaled_tally
#print axioms exceptional_zero
