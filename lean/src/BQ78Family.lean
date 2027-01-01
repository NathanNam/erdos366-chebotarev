import BQ78Leaf
import Mathlib.Data.Nat.GCD.BigOperators

namespace Erdos366.BatchGate
open NumberField OAI.NumberTheory.Transcendence.Arith Erdos366.RingGate
open Erdos366.AgreeGate Erdos366.CollisionGate
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E]

open Finset
def baseProduct (S : Finset ℕ) := ∏ q ∈ S, q

def PrimeSet (S : Finset ℕ) := ∀ q ∈ S, Nat.Prime q

theorem coprime_prod {S : Finset ℕ} (hs : PrimeSet S) {p : ℕ} (hp : p.Prime)
    (out : p ∉ S) : Nat.Coprime (baseProduct S) p := by
  apply Nat.coprime_prod_left_iff.mpr
  intro q hq
  refine (hp.coprime_iff_not_dvd.mpr ?_).symm
  intro d
  exact out ((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp d ▸ hq)

theorem support_cover (E : Type) [Field E] [NumberField E] {S : Finset ℕ} (hs : PrimeSet S)
    {p H : ℕ} (hp : p.Prime) (out : p ∉ S) (support : Supported (baseProduct S) p H) :
    Covers (Places E (insert p S)) H := by
  intro q hq v eq
  rw [mem_places,eq]
  obtain ⟨prime,d,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨n,hn⟩ := support.2
  have dq := prime.dvd_of_dvd_pow (d.trans hn)
  by_contra ne
  have pall : PrimeSet (insert p S) := by
    intro a ha
    rcases mem_insert.mp ha with rfl|k
    · exact hp
    · exact hs a k
  have c := (coprime_prod pall prime ne).symm
  rw [baseProduct,prod_insert out,mul_comm] at c
  exact prime.coprime_iff_not_dvd.mp c dq

def width (H p b r : ℕ) : ℝ := Real.log H + (r:ℝ) / b * Real.log p

theorem log_total (E : Type) [Field E] [NumberField E] {H p b : ℕ}
    (hH : 0 < H) (hp : 0 < p) (hb : 0 < b) (r : ℕ) :
    Real.log (total E H p b r) =
      (b:ℝ) * Module.finrank ℤ (𝓞 E) * width H p b r := by
  have bp : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have h1 : (H:ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have h2 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [total,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Real.log_mul (pow_ne_zero _ h1) (pow_ne_zero _ h2),
    Real.log_pow,Real.log_pow,Nat.cast_mul,Nat.cast_mul,width]
  field_simp

end
end Erdos366.BatchGate
