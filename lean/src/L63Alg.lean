import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! The elementary part of Spectral, Lemma 6.3. The coefficient ring may
have zero divisors. Only regularity of c modulo the smaller cutoff is used. -/

namespace Global366.Jet.L63

set_option autoImplicit false
set_option maxHeartbeats 800000
variable {S : Type} [CommRing S] {c P ξ t η : S} {j n L : ℕ}

/-- Collect the terms of the binomial expansion with at least j factors
of ξ into a single multiplier, chosen at the upper cutoff alone. -/
theorem multiplier (hξ : ξ ∣ c - P) (ht : t ∣ P ^ n) (hL : j + n ≤ L + 1) :
    ∃ η : S, t ∣ c ^ L - η * ξ ^ j := by
  have h : c ^ L ∈ Ideal.span ({t, ξ ^ j} : Set S) := by
    rw [show c ^ L = (c - P + P) ^ L by rw [sub_add_cancel], add_pow]
    apply sum_mem
    intro k _
    rw [Ideal.mem_span_pair]
    by_cases hk : j ≤ k
    · have h₁ : ξ ^ j ∣ (c - P) ^ k := (pow_dvd_pow ξ hk).trans (pow_dvd_pow_of_dvd hξ _)
      obtain ⟨a, ha⟩ := dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left h₁ (P ^ (L - k))) (L.choose k : S)
      exact ⟨0, a, by rw [zero_mul, zero_add, mul_comm, ha]⟩
    · have h₂ : t ∣ P ^ (L - k) := ht.trans (pow_dvd_pow P (by omega))
      obtain ⟨a, ha⟩ := dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h₂ ((c - P) ^ k)) (L.choose k : S)
      exact ⟨a, 0, by rw [zero_mul, add_zero, mul_comm, ha]⟩
  obtain ⟨a, η, ha⟩ := Ideal.mem_span_pair.mp h
  exact ⟨η,a,by rw [← ha,add_sub_cancel_right,mul_comm]⟩

theorem regular_power (hc : ∀ a : S, t ∣ c * a → t ∣ a) (L : ℕ) :
    ∀ a : S, t ∣ c ^ L * a → t ∣ a := by
  induction L with
  | zero => simp
  | succ L ih =>
    intro a ha
    rw [pow_succ', mul_assoc] at ha
    exact ih a (hc _ ha)

/-- Both factors of a regular element are regular modulo the cutoff. -/
theorem regular_factor {d : S} (hc : ∀ a : S, t ∣ c * a → t ∣ a)
    (he : t ∣ c ^ L - η * d) : ∀ a : S, t ∣ η * a → t ∣ a := by
  intro a ha
  apply regular_power hc L a
  have h := dvd_add (dvd_mul_of_dvd_left he a) (dvd_mul_of_dvd_left ha d)
  convert h using 1
  ring

theorem regular_parameter (hc : ∀ a : S, t ∣ c * a → t ∣ a)
    (he : t ∣ c ^ L - η * ξ ^ j) (hj : 0 < j) :
    ∀ a : S, t ∣ ξ * a → t ∣ a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [pow_succ', mul_left_comm η] at he
  exact regular_factor hc he

theorem power_kills (he : t ∣ c ^ L - η * ξ ^ j) :
    ∀ a : S ⧸ Ideal.span ({t, ξ ^ j} : Set S), (c ^ L) • a = 0 := by
  let I := Ideal.span ({t, ξ ^ j} : Set S)
  obtain ⟨u, hu⟩ := he
  have hz : Ideal.Quotient.mk I (c ^ L) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_pair.mpr ⟨u, η, by rw [mul_comm u, ← hu, sub_add_cancel]⟩
  intro a
  change Ideal.Quotient.mk I (c ^ L) * a = 0
  rw [hz,zero_mul]

theorem kernel_eq (hc : ∀ a : S, t ∣ c * a → t ∣ a)
    (he : t ∣ c ^ L - η * ξ ^ j) :
    let I := Ideal.span ({c ^ L, t} : Set S)
    LinearMap.ker (LinearMap.mulLeft (S ⧸ I) (Ideal.Quotient.mk I η)) =
      Ideal.span ({Ideal.Quotient.mk I (ξ ^ j)} : Set (S ⧸ I)) := by
  let I := Ideal.span ({c ^ L, t} : Set S)
  have hη := regular_factor hc he
  obtain ⟨w, hw⟩ := he
  ext a
  rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, Ideal.mem_span_singleton]
  constructor
  · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem]
    intro h
    obtain ⟨u,v,hx⟩ := Ideal.mem_span_pair.mp h
    refine ⟨Ideal.Quotient.mk I u, ?_⟩
    rw [← map_mul,Ideal.Quotient.eq]
    have hdiv : t ∣ x - ξ ^ j * u := by
      apply hη
      refine ⟨u * w + v, ?_⟩
      rw [mul_sub, ← hx, mul_add, mul_left_comm t, ← hw]
      ring
    obtain ⟨y, hy⟩ := hdiv
    exact Ideal.mem_span_pair.mpr ⟨0, y, by rw [zero_mul,zero_add,mul_comm y,hy]⟩
  · rintro ⟨x,rfl⟩
    rw [← mul_assoc, ← map_mul]
    have hz : Ideal.Quotient.mk I (η * ξ ^ j) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_pair.mpr ⟨1, -w, by rw [one_mul,neg_mul,mul_comm w,← hw]; ring⟩
    rw [hz,zero_mul]

#print axioms multiplier
#print axioms regular_power
#print axioms regular_factor
#print axioms regular_parameter
#print axioms power_kills
#print axioms kernel_eq

end Global366.Jet.L63
