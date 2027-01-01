import SK175Selected

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

/-- Each prime in the prefix contributes precisely the prefix exponent. -/
theorem modulusOrder178 (p : Nat.Primes) (pr : Finset Nat.Primes)
    (hp : p ∈ pr) (k : ℕ) : (modulus pr k).factorization p.val = k := by
  rw [modulus, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_prod (fun q _ => q.prop.ne_zero), Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem p hp]
  · rw [p.prop.factorization, Finsupp.single_eq_same, mul_one]
  · intro q _ hq
    have hne : q.val ≠ p.val := fun h => hq (Subtype.ext h)
    rw [q.prop.factorization, Finsupp.single_apply, ite_eq_right hne]

/-- Keep every prime of the extended prefix while choosing the exact
p-order L of the cofactor. Only L-k more powers of p are required. -/
theorem cofactor178 (p : Nat.Primes) (pr : Finset Nat.Primes) (hp : p ∈ pr)
    (k L : ℕ) (hk : k ≤ L) :
    ∃ n : ℕ, 0 < n ∧ modulus pr k ∣ n ∧ n.factorization p.val = L ∧ p.val^L ∣ n := by
  have hm := modulusPositive pr k
  have hs : 0 < p.val ^ (L-k) := pow_pos p.prop.pos _
  refine ⟨modulus pr k * p.val^(L-k), mul_pos hm hs, dvd_mul_right _ _, ?_, ?_⟩
  · rw [Nat.factorization_mul hm.ne' hs.ne', Finsupp.add_apply, modulusOrder178 p pr hp,
      p.prop.factorization_pow, Finsupp.single_eq_same, Nat.add_sub_of_le hk]
  · have hd : p.val^k ∣ modulus pr k :=
      pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun q : Nat.Primes => q.val) hp) _
    have hx := mul_dvd_mul_right hd (p.val^(L-k))
    rwa [← pow_add, Nat.add_sub_of_le hk] at hx

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.modulusOrder178
#print axioms Erdos366.Skeleton.Neutral.cofactor178
