import Mathlib.RingTheory.Frobenius
import OAI.NumberTheory.Beal.Frobenius
import OAI.NumberTheory.Beal.Jets.PrismTensor

namespace Erdos366.Frob
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith NumberField
open scoped Pointwise

variable {E : Type} [Field E] [NumberField E]

/-- The arithmetic Frobenius condition implies membership in the actual
stabilizer of the prime and induces the power map on its residue field. -/
theorem arith_spec (w : FinPlace E) (σ : Gal(E/ℚ)) :
    IsArithFrobAt ℤ σ w.asIdeal ↔
      σ ∈ MulAction.stabilizer (Gal(E/ℚ)) w.asIdeal ∧
      ∀ x : 𝓞 E, Ideal.Quotient.mk w.asIdeal (σ • x) =
        (Ideal.Quotient.mk w.asIdeal x) ^ w.resPrime.val := by
  constructor
  · intro hσ
    exact ⟨IsArithFrobAt.mem_stabilizer hσ, fun x => hσ.mk_apply x⟩
  · rintro ⟨_,h⟩ x
    change σ • x - x ^ w.resPrime.val ∈ w.asIdeal
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
    exact h x

/-- The upstream chosen Frobenius has this property at every prime,
including primes with nontrivial inertia. -/
theorem arith_chosen [IsGalois ℚ E] (w : FinPlace E) :
    IsArithFrobAt ℤ (frob w) w.asIdeal := by
  intro x
  exact (w.abv_lt_one_iff ((frob w) • x - x ^ w.resPrime.val)).mp (frob_spec w x)

theorem arith_iterate (w : FinPlace E) (σ : Gal(E/ℚ))
    (hσ : IsArithFrobAt ℤ σ w.asIdeal) (r : ℕ) (x : 𝓞 E) :
    Ideal.Quotient.mk w.asIdeal (σ^r • x) =
      (Ideal.Quotient.mk w.asIdeal x) ^ (w.resPrime.val^r) := by
  induction r with
  | zero => rw [pow_zero, one_smul, pow_zero, pow_one]
  | succ r ih =>
    rw [pow_succ' σ, mul_smul, (arith_spec w σ).mp hσ |>.2, ih, ← pow_mul, pow_succ]

theorem arith_mod (w : FinPlace E) (σ : Gal(E/ℚ))
    (hσ : IsArithFrobAt ℤ σ w.asIdeal) (r : ℕ) (x : 𝓞 E) :
    x^(w.resPrime.val^r) - σ^r • x ∈ w.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_pow,arith_iterate w σ hσ,sub_self]

end
end Erdos366.Frob
