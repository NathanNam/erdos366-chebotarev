import ThueTable0
import ThueTable15
import ThueTable53
import ThueTable79
import ThueReduction

namespace Thue366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

theorem complete : Covered 0 105 := join (join band0 band15) (join band53 band79)

theorem small : Small := reduce complete

variable {n u d c t : ℕ}

def Bounds (c d t : ℕ) : Prop :=
  8197≤t ∧ t%6=1 ∧ 4099≤d ∧ d^100<2^9258 ∧ (c=3 → d^100<2^9206)

theorem combine (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hc : c=1 ∨ c=3) (hs : Squarefree d) (hp : ∀ p ∈ d.primeFactors, p%3=1)
    (eq : u^2+u+1=c*d^3*t^2) : Bounds c d t := by
  obtain ⟨ht,h6⟩ := lower small hn hf he hc hs hp eq
  obtain ⟨_,h,_,h3⟩ := upper hn hf he hc eq ht
  exact ⟨by omega,h6,(Kernel366.size_kernel hn hf he hc hs hp eq).1,h,fun z => (h3 z).2⟩

theorem mixed (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hc : c=1 ∨ c=3) (hp : Nat.Prime d) (eq : u^2+u+1=c*d^3*t^2) :
    Bounds c d t := by
  have hd : d^3 ∣ u^2+u+1 := by
    rw [eq];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ne : d≠3 := by
    rintro rfl
    have := (Nat.prime_three.pow_dvd_iff_le_factorization
      (show u^2+u+1≠0 by omega)).mp hd
    have := Odd366.three_le_one u
    omega
  have h3 := (Factor366.primitive (Odd366.root_gt hn he) hp ne
    ((dvd_pow_self d (by decide : 3≠0)).trans hd)).2
  exact combine hn hf he hc hp.squarefree (by simpa [hp.primeFactors] using h3) eq

theorem factors (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3) :
    ∃ c d t : ℕ, (c=1 ∨ c=3) ∧ Squarefree d ∧
      (∀ p ∈ d.primeFactors, p%3=1 ∧ Odd (n.factorization p)) ∧
      u^2+u+1=c*d^3*t^2 ∧ Bounds c d t ∧
      (2^150 ≤ u → 65539 ≤ d) := by
  obtain ⟨c,d,t,hc,_,_,hs,hp,eq,ho⟩ := Kernel366.decompose hn hf he
  exact ⟨c,d,t,hc,hs,fun p h => ⟨hp p h,ho p h⟩,eq,combine hn hf he hc hs hp eq,
    (Kernel366.size_kernel hn hf he hc hs hp eq).2⟩

theorem floor (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3) :
    2^31 < u ∧ 2^93 < n+1 := by
  obtain ⟨c,d,t,hc,_,_,eq,h,_⟩ := factors hn hf he
  have lo := Nat.mul_le_mul (Nat.mul_le_mul (show 1≤c by omega)
    (Nat.pow_le_pow_left h.2.2.1 3)) (Nat.pow_le_pow_left h.1 2)
  have hl : 2^31 < u := by
    by_contra! hz
    have hh := Nat.pow_le_pow_left hz 2
    omega
  exact ⟨hl,he.symm ▸ (show 2^93 < u^3 from
    (by decide : (2:ℕ)^93 < (2^31+1)^3).trans_le (Nat.pow_le_pow_left hl 3))⟩

end Thue366
#print axioms Thue366.complete
#print axioms Thue366.small
#print axioms Thue366.combine
#print axioms Thue366.mixed
#print axioms Thue366.factors
#print axioms Thue366.floor
