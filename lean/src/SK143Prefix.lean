import SK143Terms
import P13Tower

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (b : Stage d)

/-- Spectral 13518–13521. The local prefix terms recombine to the total mass times the
mean logarithm of the common modulus. No positivity of G is required. -/
theorem prefixIdentity (G : ℕ) :
    weighted E b.pr (fun p _ => prefixTerm d p G) = rTotal d * logPrefix d b G := by
  calc
    _ = ∑ p ∈ b.pr, prefixTerm d p G := by
      unfold weighted
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_mul]
      exact (congrArg (fun x : ℝ => x * prefixTerm d p G)
        (Erdos366.Prices.Laws.pweight_one E p.property)).trans (one_mul _)
    _ = _ := by
      unfold prefixTerm logPrefix
      rw [← prefix_sum G b.pr (fun p l => rTotal d * (l * Real.log p.val)),
        ← prefix_smul G (rTotal d)]
      apply congrArg (prefixMean G)
      funext l
      rw [modulus, Nat.cast_pow, Real.log_pow, Nat.cast_prod, Real.log_prod,
        ← Finset.mul_sum, ← Finset.mul_sum]
      exact fun p _ => (Nat.cast_pos.mpr p.property.pos).ne'

end
end Erdos366.Skeleton.Neutral
