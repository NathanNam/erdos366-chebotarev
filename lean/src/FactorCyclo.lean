import FactorOdd

namespace Factor366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w Y : PadicAlgCl p.val} {d t q g : ℝ} {b : ℕ}

open Weighted93

def primitiveHit (n u : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p%3=1 ∧ ¬p ∣ u-1 ∧
    n.factorization p=(u^2+u+1).factorization p ∧
    Odd (n.factorization p) ∧ p^3 ∣ (u^2+u+1)

theorem from_nonsquare {n u : ℕ} (hn : 0<n) (hf : Nat.Full 2 n)
    (he : n+1=u^3) (hns : ∀ k : ℕ, u^2+u+1 ≠ k^2 ∧ u^2+u+1 ≠ 3*k^2) : primitiveHit n u := by
  have hu : 1<u := by
    by_contra! ht
    have := Nat.pow_le_pow_left ht 3
    rw [one_pow] at this
    omega
  have en : n=(u-1)*(u^2+u+1) := by
    apply Nat.add_right_cancel (m:=1)
    rw [he]
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hu.le
    rw [hr,show 1+r-1=r by omega]
    ring
  obtain ⟨p,hp,h3,hodd⟩ := odd_factor (by positivity) hns
  have hd : p ∣ u^2+u+1 := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at hodd
    exact hodd Even.zero
  obtain ⟨hnp,hmod⟩ := primitive hu hp h3 hd
  have hl : 7 ≤ p := by
    have h4 : p ≠ 4 := fun z => (by decide : ¬ Nat.Prime 4) (z ▸ hp)
    have h2 := hp.two_le
    omega
  have e : n.factorization p=(u^2+u+1).factorization p := by
    rw [en,Nat.factorization_mul (by omega) (by positivity),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnp,zero_add]
  rw [← e] at hodd
  have odd : Odd (n.factorization p) := Nat.not_even_iff_odd.mp hodd
  have hn' := (hp.pow_dvd_iff_le_factorization hn.ne').mp
    (hf _ (Nat.mem_primeFactors.mpr ⟨hp,by rw [en]; exact dvd_mul_of_dvd_right hd _,hn.ne'⟩))
  refine ⟨p,hp,hl,hmod,hnp,e,odd,?_⟩
  rw [hp.pow_dvd_iff_le_factorization (by positivity),← e]
  rw [Nat.even_iff] at hodd
  omega

theorem high_cube {n u : ℕ} (hn : 0<n) (hf : Nat.Full 2 n)
    (he : n+1=u^3) (hi : 2^910 ≤ weight (n+1)) : primitiveHit n u :=
  from_nonsquare hn hf he (pell_exclusion hn hf he hi)

theorem top_prime {n : ℕ} (hn : 0<n) (hf : Nat.Full 2 n)
    (hg : Nat.Full 3 (n+1)) (hi : 2^911 ≤ weight (n+1)) :
    ∃ u : ℕ, n+1=u^3 ∧ Squarefree u ∧ Nat.Coprime u 6 ∧ primitiveHit n u := by
  obtain ⟨u,he,hs,hc⟩ := Mixed366.top_cube hf hg hi
  exact ⟨u,he,hs,hc,high_cube hn hf he (by omega)⟩

end
end Factor366
#print axioms Factor366.from_nonsquare
#print axioms Factor366.high_cube
#print axioms Factor366.top_prime
