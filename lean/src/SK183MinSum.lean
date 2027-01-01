import SK183MinBall

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open Real NumberField Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (Basis finrank)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} {E : Place K → ℝ}

/-- Compare the preprint's actual radii and the library's projective
minima in both directions, with the same rounding budget for every row. -/
theorem sandwich183 (hg : Good g) (hE : Rounds g E) {i : ℕ} (hi : i < finrank K V) :
    minHeight g i ≤ minima183 g i ∧
    minima183 g i ≤ minHeight g i + fieldLoss K + mean E := by
  have hd := discrete183 hg hE
  constructor
  · exact hg.discrete.minimum_le ((hd.lt_finrank i hi).trans_le
      (Submodule.finrank_mono (spanDown183 hg _)))
  · exact hd.minimum_le ((hg.discrete.lt_finrank i hi).trans_le
      (Submodule.finrank_mono (spanUp183 hg hE _)))

/-- Uniform overhead per dimension in the actual (unscaled) lattice. -/
def overhead183 (d : ℕ) (E : Place K → ℝ) : ℝ := loss d E + (fieldLoss K + mean E)

/-- The numerical part of Dminima in arbitrary finite rank, relative
to the gauge determinant cost. No asymptotic limit is needed. -/
theorem sumMinima183 (hg : Good g) (hE : Rounds g E) :
    (∑ i ∈ Finset.range (finrank K V), minima183 g i) - cost g ∈
      Set.Icc 0 (finrank K V * overhead183 (finrank K V) E) := by
  have hc := hg.sum_minHeight hE
  refine ⟨sub_nonneg.mpr ((sub_nonneg.mp hc.1).trans
    (Finset.sum_le_sum fun i hi => (sandwich183 hg hE (Finset.mem_range.mp hi)).1)),?_⟩
  have he := Finset.sum_le_sum (s := Finset.range (finrank K V))
    fun i hi => (sandwich183 hg hE (Finset.mem_range.mp hi)).2
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,nsmul_eq_mul] at he
  rw [overhead183,mul_add,mul_add]
  linarith only [hc.2,he]

/-- All the physical minima are attained together by one basis. -/
theorem basisMinima183 (hg : Good g) (hE : Rounds g E) {d : ℕ} (hd : finrank K V = d) :
    ∃ B : Basis (Fin d) K V, ∀ i : Fin d, B i ∈ ball g (minima183 g i.val) := by
  obtain ⟨B,hB,he⟩ := (discrete183 hg hE).exists_basis hd
  exact ⟨B,fun i => (ballIff183 hg (B.ne_zero i)).mpr ⟨hB i,(he i).le⟩⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sandwich183
#print axioms Erdos366.Skeleton.Neutral.overhead183
#print axioms Erdos366.Skeleton.Neutral.sumMinima183
#print axioms Erdos366.Skeleton.Neutral.basisMinima183
