import KernelBounds

namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

open Finset Weighted93

/-- Product formed from n alone. Primes of the first factor u−1 can also enter. -/
def oddProduct (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p%3=1 ∧ n.factorization p % 2=1), p

variable {n u : ℕ}

theorem included {d : ℕ} (hn : 0<n) (hs : Squarefree d)
    (hp : ∀ p ∈ d.primeFactors, p%3=1)
    (ho : ∀ p ∈ d.primeFactors, Odd (n.factorization p)) : d ∣ oddProduct n := by
  apply (Nat.prod_primeFactors_of_squarefree hs).symm.dvd.trans
  apply prod_dvd_prod_of_subset
  intro p h
  have hv := Nat.odd_iff.mp (ho p h)
  have hd : p ∣ n := by
    by_contra hh
    rw [Nat.factorization_eq_zero_of_not_dvd hh] at hv
    contradiction
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp h).1,hd,hn.ne'⟩,hp p h,hv⟩

theorem product_bounds (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3) :
    4099 ≤ oddProduct n ∧ (2^450 ≤ n+1 → 65539 ≤ oddProduct n) := by
  obtain ⟨c,d,t,hc,_,_,hs,hp,eq,ho⟩ := decompose hn hf he
  obtain ⟨lo,hi⟩ := size_kernel hn hf he hc hs hp eq
  have pos : 0 < oddProduct n := prod_pos (fun p h =>
    (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.pos)
  have h := Nat.le_of_dvd pos (included hn hs hp ho)
  refine ⟨lo.trans h, fun hz => (hi ?_).trans h⟩
  by_contra! hu
  have := Nat.pow_le_pow_left (show u ≤ 2^150-1 by omega) 3
  omega

theorem top (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hi : Sieve366.High (n+1)) :
    65539 ≤ oddProduct n ∧ (3 ∣ n → 5 ≤ n.primeFactors.card) := by
  obtain ⟨_,u,he,_⟩ := Sieve366.high_cube hn hf hg hi
  have h := (cube_interval hn hf he hi).1
  have ha : 2^450 ≤ n+1 := by
    rw [he]
    exact (by decide : (2:ℕ)^450≤(2^150)^3).trans (Nat.pow_le_pow_left (by omega) 3)
  refine ⟨(product_bounds hn hf he).2 ha, fun h3 => ?_⟩
  by_contra! hc
  exact four_three hn hf he hi (by omega) h3

theorem ceiling (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hh : oddProduct n < 65539 ∨ (3 ∣ n ∧ n.primeFactors.card ≤ 4)) :
    n+1 < 2^451 ∧ weight (n+1) < 2^910 := by
  have h : ¬Sieve366.High (n+1) := by
    intro hi
    obtain ⟨h1,h2⟩ := top hn hf hg hi
    rcases hh with v|⟨v,w⟩
    · exact v.not_ge h1
    · have := h2 v; omega
  exact ⟨lt_of_not_ge (fun a => h (Sieve366.large (.inl a))),
    lt_of_not_ge (fun a => h (Sieve366.large (.inr a)))⟩

end Kernel366
#print axioms Kernel366.included
#print axioms Kernel366.product_bounds
#print axioms Kernel366.top
#print axioms Kernel366.ceiling
