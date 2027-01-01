import KernelBounds

namespace Thue366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

def Small : Prop :=
  ∀ {u m c t : ℕ}, 1<u → 4099≤m → m≤2^102 → (c=1 ∨ c=3) → 1<t → t≤8192 →
    u^2+u+1=c*t^2*m^3 → False

variable {u c t d n : ℕ}

/-- Each prime in the square factor (with any multiplicity) is 1 modulo 6. -/
theorem square_primes (hu : 1<u) (eq : u^2+u+1=c*d^3*t^2)
    {r : ℕ} (hr : Nat.Prime r) (hd : r ∣ t) : r%6=1 := by
  have h2 : r^2 ∣ u^2+u+1 := by
    rw [eq];exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) _
  have ne : r≠3 := by
    rintro rfl
    have := (Nat.prime_three.pow_dvd_iff_le_factorization
      (show u^2+u+1≠0 by omega)).mp h2
    have := Odd366.three_le_one u
    omega
  have hr3 := (Factor366.primitive hu hr ne
    ((dvd_pow_self r (by decide : 2≠0)).trans h2)).2
  have h := hr.eq_two_or_odd
  omega

theorem square_six (hu : 1<u) (eq : u^2+u+1=c*d^3*t^2) : t%6=1 := by
  have ht : t≠0 := by rintro rfl; simp at eq
  have mod6 (r : ℕ) (hr : r ∈ t.primeFactors) : r^t.factorization r%6=1 := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
    rw [Nat.pow_mod,square_primes hu eq hp hd,one_pow]
    rfl
  calc
    t%6 = (∏ r ∈ t.primeFactors, r^t.factorization r)%6 :=
      congrArg (· % 6) (Nat.prod_primeFactors_pow_factorization ht)
    _ = (∏ r ∈ t.primeFactors, r^t.factorization r%6)%6 := Finset.prod_nat_mod _ _ _
    _ = (∏ _r ∈ t.primeFactors, 1)%6 :=
      congrArg (· % 6) (Finset.prod_congr rfl mod6)
    _ = 1 := by simp

theorem size_u (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3) :
    u ≤ 5217055315448212533436546086658790250114530631 := by
  have hg : Nat.Full 3 (n+1) := he.symm ▸ Paired366.power_full u 3
  have h := Full366.size hn hf hg
  rw [he,←pow_mul] at h
  by_contra! hm
  exact h.not_ge ((by decide +kernel : (2:ℕ)^45561 ≤
    5217055315448212533436546086658790250114530632^(3*100)).trans
    (Nat.pow_le_pow_left hm _))

theorem initial (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (eq : u^2+u+1=c*d^3*t^2) : d≤2^102 := by
  have hd : d^3 ∣ u^2+u+1 := by
    rw [eq];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hi := Nat.le_of_dvd (by omega) hd
  have hu : u ≤ 2^152 := (size_u hn hf he).trans (by decide)
  by_contra! hz
  have := Nat.pow_le_pow_left hu 2
  have := Nat.pow_le_pow_left hz.le 3
  omega

theorem lower (small : Small) {n u c d t : ℕ} (hn : 0<n) (hf : Nat.Full 2 n)
    (he : n+1=u^3) (hc : c=1 ∨ c=3) (hs : Squarefree d)
    (hp : ∀ p ∈ d.primeFactors, p%3=1) (eq : u^2+u+1=c*d^3*t^2) :
    8192 < t ∧ t%6=1 := by
  have hu := Odd366.root_gt hn he
  have h6 := square_six hu eq
  have ht : 1<t := by
    by_contra! ht
    rw [show t=1 by omega,one_pow,mul_one] at eq
    obtain ⟨h1,h3⟩ := Odd366.no_power hn hf he 3 d (by decide)
    rcases hc with rfl|rfl
    · exact h1 (by simpa using eq)
    · exact h3 eq
  have hd := (Kernel366.size_kernel hn hf he hc hs hp eq).1
  exact ⟨lt_of_not_ge (fun h => small hu hd (initial hn hf he eq) hc ht h
    (eq.trans (mul_right_comm c _ _))), h6⟩

theorem prime_lower (small : Small) {n u c p t : ℕ} (hn : 0<n) (hf : Nat.Full 2 n)
    (he : n+1=u^3) (hc : c=1 ∨ c=3) (hp : Nat.Prime p) (eq : u^2+u+1=c*p^3*t^2) :
    8192 < t ∧ t%6=1 := by
  apply lower small hn hf he hc hp.squarefree _ eq
  have hd : p^3 ∣ u^2+u+1 := by
    rw [eq];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ne : p≠3 := by
    rintro rfl
    have := (Nat.prime_three.pow_dvd_iff_le_factorization
      (show u^2+u+1≠0 by omega)).mp hd
    have := Odd366.three_le_one u
    omega
  have h3 := (Factor366.primitive (Odd366.root_gt hn he) hp ne
    ((dvd_pow_self p (by decide : 3≠0)).trans hd)).2
  simpa [hp.primeFactors] using h3

/-- This estimate needs only the lower bound on the square factor.
It also applies when d is prime. -/
theorem upper (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hc : c=1 ∨ c=3) (eq : u^2+u+1=c*d^3*t^2) (ht : 8192<t) :
    d≤7399124545020996541548029238 ∧ d^100<2^9258 ∧ d<2^93 ∧
    (c=3 → d≤5130266423614818369739975797 ∧ d^100<2^9206) := by
  have hu := size_u hn hf he
  have h6 := square_six (Odd366.root_gt hn he) eq
  have ht' : 8197≤t := by omega
  have hh := Nat.pow_le_pow_left hu 2
  have bound : c*d^3*t^2≤5217055315448212533436546086658790250114530631^2+
      5217055315448212533436546086658790250114530631+1 := by omega
  have hd : d≤7399124545020996541548029238 := by
    by_contra! hz
    have low := Nat.mul_le_mul (Nat.mul_le_mul (show 1≤c by omega)
      (Nat.pow_le_pow_left (show 7399124545020996541548029239≤d by omega) 3))
      (Nat.pow_le_pow_left ht' 2)
    omega
  refine ⟨hd,(Nat.pow_le_pow_left hd 100).trans_lt (by decide +kernel),
    hd.trans_lt (by decide),fun h3 => ?_⟩
  have hd3 : d≤5130266423614818369739975797 := by
    by_contra! hz
    have low := Nat.mul_le_mul (Nat.mul_le_mul (show 3≤c by omega)
      (Nat.pow_le_pow_left (show 5130266423614818369739975798≤d by omega) 3))
      (Nat.pow_le_pow_left ht' 2)
    omega
  exact ⟨hd3,(Nat.pow_le_pow_left hd3 100).trans_lt (by decide +kernel)⟩

end Thue366
#print axioms Thue366.square_primes
#print axioms Thue366.square_six
#print axioms Thue366.size_u
#print axioms Thue366.initial
#print axioms Thue366.lower
#print axioms Thue366.prime_lower
#print axioms Thue366.upper
