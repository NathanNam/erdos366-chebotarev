import MixedUnits

namespace Mixed366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open Finset Weighted93

def pack (f : ℕ → ℕ) (a : ℕ) : ℕ :=
  ∏ p ∈ a.primeFactors, p ^ f (a.factorization p)

theorem pack_pos (f : ℕ → ℕ) (a : ℕ) : 0 < pack f a :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem pack_val (f : ℕ → ℕ) (hf : f 0 = 0) (a p : ℕ) :
    (pack f a).factorization p = f (a.factorization p) := by
  unfold pack
  rw [Nat.factorization_prod (fun q h => pow_ne_zero _
    (Nat.prime_of_mem_primeFactors h).ne_zero), Finsupp.finsetSum_apply]
  have eq := Finset.sum_congr (s₁:=a.primeFactors)
    (f:=fun q => (q^f (a.factorization q)).factorization p)
    (g:=fun q => if q=p then f (a.factorization p) else 0) rfl
    (fun q h => by
      rw [Nat.factorization_pow,(Nat.prime_of_mem_primeFactors h).factorization,
        Finsupp.smul_apply,Finsupp.single_apply,smul_eq_mul]
      split <;> simp_all only [mul_one,mul_zero])
  rw [eq,Finset.sum_ite_eq']
  split
  · rfl
  next h =>
    have z : a.factorization p = 0 := by
      simpa only [Finsupp.mem_support_iff,not_not] using
        (show p ∉ a.factorization.support by simpa only [Nat.support_factorization] using h)
    rw [z,hf]

def mass (a : ℕ) := pack units a

theorem mass_val (a p : ℕ) : (mass a).factorization p = units (a.factorization p) :=
  pack_val _ (by decide) a p

theorem mass_pos (a : ℕ) : 0 < mass a := pack_pos _ _

theorem small_mass {a : ℕ} (ha : 0 < a) : mass a ≤ a ^ 38 := by
  apply Nat.le_of_dvd (pow_pos ha _)
  apply (Nat.factorization_le_iff_dvd (mass_pos _).ne' (pow_pos ha _).ne').mp
  intro p
  rw [mass_val,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact units_bound _

end
end Mixed366
#print axioms Mixed366.pack_pos
#print axioms Mixed366.pack_val
#print axioms Mixed366.mass_val
#print axioms Mixed366.mass_pos
#print axioms Mixed366.small_mass
