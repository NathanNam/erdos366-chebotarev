import OAI.NumberTheory.Beal.Frobenius
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Frobenius

namespace Erdos366.Skeleton.Neutral
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open scoped Pointwise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- The library's chosen Frobenius satisfies Mathlib's arithmetic convention. -/
theorem old_frob_at (v : FinPlace E) : IsArithFrobAt ℤ (frob v) v.asIdeal := by
  intro x
  exact (v.abv_lt_one_iff (frob v • x - x ^ v.resPrime.val)).mp (frob_spec v x)

/-- Two lifts of arithmetic Frobenius differ by inertia, which has order
one at an unramified place. -/
theorem old_frob_unique (v : FinPlace E) (hu : v.e = 1)
    (σ : Gal(E/ℚ)) (hσ : IsArithFrobAt ℤ σ v.asIdeal) : frob v = σ := by
  have hin : v.asIdeal.inertia Gal(E/ℚ) = ⊥ := by
    rw [← Subgroup.card_eq_one,
      Ideal.card_inertia_eq_ramificationIdxIn (v.asIdeal.under ℤ),
      Ideal.ramificationIdxIn_eq_ramificationIdx _ v.asIdeal Gal(E/ℚ)]
    exact hu
  have hm := IsArithFrobAt.mul_inv_mem_inertia (old_frob_at v) hσ
  rw [hin, Subgroup.mem_bot, mul_inv_eq_one] at hm
  exact hm

/-- Arithmetic Frobenius is equivariant for the left action on places
and conjugation on labels at every place of ramification index one. -/
theorem old_frob_smul (v : FinPlace E) (g : Gal(E/ℚ)) (hu : v.e = 1) :
    frob (g • v) = g * frob v * g⁻¹ := by
  apply old_frob_unique _ (by rw [FinPlace.e_smul, hu])
  rw [FinPlace.asIdeal_smul]
  exact IsArithFrobAt.conj (old_frob_at v) g

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_frob_at
#print axioms Erdos366.Skeleton.Neutral.old_frob_unique
#print axioms Erdos366.Skeleton.Neutral.old_frob_smul
