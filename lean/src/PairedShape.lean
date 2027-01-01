import Consecutive
import Mathlib.Data.Nat.Squarefree

namespace Paired366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1300

open Finset

theorem singleton {k t p : ℕ} (hk : 0 < k) (ht : 1 < t)
    (hp : Nat.Prime p) (hd : p ∣ t-1) (hn : ¬p^2 ∣ t-1)
    (h : Nat.Full 2 (t^k-1)) : p ∣ k := by
  let z := ∑ i ∈ range k, t^i
  have he : z * (t-1) = t^k-1 := geom_sum_mul_of_one_le ht.le k
  have ht' : 1 < t^k := by simpa using Nat.pow_lt_pow_left ht hk.ne'
  have hq := h p (Nat.mem_primeFactors.mpr ⟨hp, he ▸ dvd_mul_of_dvd_right hd z, by omega⟩)
  have hz : p ∣ z := by
    by_contra hbad
    rw [← he] at hq
    exact hn (((hp.coprime_iff_not_dvd.mpr hbad).pow_left 2).dvd_of_dvd_mul_left hq)
  have hx : (t : ZMod p) = 1 := by
    have h1 := (ZMod.natCast_eq_zero_iff (t-1) p).mpr hd
    rwa [Nat.cast_sub ht.le,Nat.cast_one,sub_eq_zero] at h1
  apply (ZMod.natCast_eq_zero_iff k p).mp
  have h2 := (ZMod.natCast_eq_zero_iff z p).mpr hz
  simpa [z,hx] using h2

theorem factors {k t : ℕ} (hk : 0 < k) (ht : 1 < t)
    (hf : Nat.Full 2 (t^k-1)) :
    ∃ c x y : ℕ, c ∣ k ∧ 0 < c ∧ 0 < x ∧ 0 < y ∧ t=c*x^2*y^3+1 := by
  obtain ⟨s,b,hs,hb,he,hsq⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < t-1 by omega)
  have hd : s ∣ k*b := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq,Nat.prod_primeFactors_dvd_iff (by positivity)]
    intro p h
    obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp h
    refine Nat.mem_primeFactors.mpr ⟨hp,?_,by positivity⟩
    by_cases hpb : p ∣ b
    · exact dvd_mul_of_dvd_right hpb _
    apply dvd_mul_of_dvd_left
    apply singleton hk ht hp (by rw [← he]; exact dvd_mul_of_dvd_right hp' _) _ hf
    intro bad
    rw [← he] at bad
    have hpp := (hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ b^2 from fun u => hpb (hp.dvd_of_dvd_pow u))).pow_left 2
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp) (by simpa [pow_two] using hpp.dvd_of_dvd_mul_left bad)
  obtain ⟨c,x,co,hc,hx⟩ := Nat.exists_coprime s b
  let y := Nat.gcd s b
  have hy : 0 < y := Nat.gcd_pos_of_pos_left _ hs
  change s = c*y at hc
  change b = x*y at hx
  clear_value y
  rw [hc,hx,← mul_assoc] at hd
  have hk' : c ∣ k := co.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_right hy).mp hd)
  have xp : 0 < x := Nat.pos_of_mul_pos_right (hx ▸ hb : 0 < x*y)
  refine ⟨c,x,y,hk',Nat.pos_of_dvd_of_pos hk' hk,xp,hy,?_⟩
  calc
    t = (t-1)+1 := by omega
    _ = _ := by rw [← he,hc,hx]; ring

end
end Paired366
open Paired366
#print axioms Paired366.singleton
#print axioms Paired366.factors
