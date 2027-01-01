import SK200Theta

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
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


/-- The tolerance is shared among the fixed cell multiplicities. The
extra one in its denominator also covers a profile of zero mass. -/
theorem thetaWeighted200 (D : Mesh) (q : ℕ → ℕ) {ρ : ℝ} (hρ : 1 < ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      (∑ m ∈ Finset.range D.N, (q m : ℝ) * (1/D.z m - ρ/D.z (m+1))) - ε ≤
      (∑ m ∈ Finset.range D.N, (q m : ℝ) *
        ∑ p ∈ cellPrimes183 D (ρ^j) ρ m, Real.log p.val) / ρ^j := by
  let Q := ∑ m ∈ Finset.range D.N, (q m : ℝ)
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hQ₁ : 0 < Q+1 := by linarith only [hQ]
  let η := ε / (Q+1)
  have hη : 0 < η := div_pos hε hQ₁
  have hcost : Q * η ≤ ε := calc
    _ ≤ (Q+1) * η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) hη.le
    _ = ε := mul_div_cancel₀ ε hQ₁.ne'
  have hh : ∀ᶠ j : ℕ in atTop, ∀ m ∈ Finset.range D.N,
      1/D.z m - ρ/D.z (m+1) - η ≤
        (∑ p ∈ cellPrimes183 D (ρ^j) ρ m, Real.log p.val) / ρ^j :=
    (eventually_all_finset _).mpr fun _ hm => thetaCell200 D hρ (Finset.mem_range.mp hm) hη
  filter_upwards [hh] with j hj
  apply le_trans (sub_le_sub_left hcost _)
  unfold Q
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro m hm
  rw [← mul_sub, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hj m hm) (Nat.cast_nonneg _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.thetaWeighted200
