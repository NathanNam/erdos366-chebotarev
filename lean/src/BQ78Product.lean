import BQ78Degree

namespace Erdos366.BatchGate
open NumberField OAI.NumberTheory.Transcendence.Arith Erdos366.RingGate
open Erdos366.AgreeGate Erdos366.CollisionGate
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E]

open Finset

/-- Every place over a prime of H is present, and arbitrary extra places are allowed. -/
def Covers (s : Finset (FinPlace E)) (H : ℕ) :=
  ∀ q ∈ H.primeFactors, AboveAll s q

def power (H : ℕ) (v : FinPlace E) := H.factorization v.resPrime.val

theorem expand (H : ℕ) (v : FinPlace E) :
    (v.resPrime.val ^ power H v)^v.deg =
      ∏ q ∈ H.primeFactors, if v.resPrime.val = q then (q ^ H.factorization q)^v.deg else 1 := by
  rw [prod_ite_eq]
  by_cases h : v.resPrime.val ∈ H.primeFactors
  · rw [ite_eq_left h];rfl
  · rw [ite_eq_right h,power]
    have z : H.factorization v.resPrime.val = 0 := by
      exact Finsupp.notMem_support_iff.mp (by exact h)
    rw [z,pow_zero,one_pow]

theorem scalar_index (s : Finset (FinPlace E)) (H : ℕ) (hH : 0 < H) (cover : Covers s H) :
    (∏ v ∈ s, (v.resPrime.val ^ power H v)^v.deg) = H ^ Module.finrank ℤ (𝓞 E) := by
  have eq : ∏ q ∈ H.primeFactors, q ^ H.factorization q = H :=
    Nat.prod_factorization_pow_eq_self hH.ne'
  simp_rw [expand]
  rw [prod_comm]
  refine Eq.trans ?_ (congrArg (fun i => i ^ Module.finrank ℤ (𝓞 E)) eq)
  rw [← prod_pow]
  refine prod_congr rfl fun q hq => ?_
  rw [← prod_filter,prod_pow_eq_pow_sum,total_degree s q (Nat.mem_primeFactors.mp hq).1 (cover q hq)]

theorem prefix_index (s : Finset (FinPlace E)) (p r : ℕ) (hp : p.Prime)
    (h : AboveAll s p) (split : Split E p) :
    (∏ v ∈ s, (v.resPrime.val^v.f) ^ (if v.resPrime.val = p then r else 0)) =
      p ^ (Module.finrank ℤ (𝓞 E)*r) := by
  have eq (v : FinPlace E) : (v.resPrime.val^v.f) ^ (if v.resPrime.val = p then r else 0) =
      if v.resPrime.val = p then p^r else 1 := by
    by_cases z : v.resPrime.val = p
    · rw [ite_eq_left z,ite_eq_left z,(split v z).2,pow_one,z]
    · rw [ite_eq_right z,ite_eq_right z,pow_zero]
  have card := split_count s p hp h split
  rw [Fintype.card_coe,fibre] at card
  simp_rw [eq]
  rw [← prod_filter,prod_const,card,← pow_mul,mul_comm r]

end
end Erdos366.BatchGate
