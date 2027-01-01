import OAI.NumberTheory.Beal.NeutralSubstitution.Gap

namespace Erdos366.Skeleton.Neutral
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.NeutralSubstitution
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The finitely many discriminant exceptions have bounded residue
characteristic. No congruence condition is imposed on the large prime. -/
theorem good184 (K : Type) [Field K] [NumberField K] :
    ∃ R : ℝ, ∀ p : Nat.Primes, R ≤ Real.log p.val →
      ∃ v : FinPlace K, v.resPrime = p ∧ v.abv (discr K) = 1 := by
  obtain ⟨M,hM⟩ := ((eventually_cofinite.mp (discr_unit (K := K))).image
    (fun v => Real.log v.resPrime.val)).bddAbove
  refine ⟨M+1, fun p hp => ?_⟩
  obtain ⟨_ | v, he⟩ := Place.base_surjective (K := K) (some p)
  · contradiction
  obtain rfl : v.resPrime = p := Option.some.inj he
  refine ⟨v,rfl,?_⟩
  by_contra h
  exact (lt_add_one M).not_ge (hp.trans (hM ⟨v,h,rfl⟩))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.good184
