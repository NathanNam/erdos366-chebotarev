import SK267Sharp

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


/-- Keep the signed charges at their actual weights. Only the
nonnegative width and tolerance use the common upper weight. -/
theorem weight268 {μ b N w ρ ε C : ℝ} (m s e y : L → ℝ)
    (hb : 0 < b) (ho : 0 < μ) (hn : 0 ≤ N) (hw : 0 ≤ w) (he : 0 ≤ ε)
    (hm : ∀ i, 0 ≤ m i) (hs : ∀ i, 0 ≤ s i) (hks : (∑ i, s i) = 1)
    (hmo : ∀ i, m i/μ ≤ 1+ρ) (hc : (∑ i, m i*e i) ≤ C)
    (hy : ∀ i, y i/b ≤ N*s i*w+e i+ε) :
    (∑ i, m i*y i) ≤ b*(C+μ*(N*w+(ρ*N*w+(1+ρ)*Fintype.card L*ε))) := by
  have hi (i : L) : m i * y i / b ≤ m i * e i + μ*(1+ρ)*(N*s i*w+ε) := by
    have hpos := add_nonneg (mul_nonneg (mul_nonneg hn (hs i)) hw) he
    have hl := mul_le_mul_of_nonneg_left (hy i) (hm i)
    have hr := mul_le_mul_of_nonneg_right ((div_le_iff₀' ho).mp (hmo i)) hpos
    rw [mul_div_assoc]
    linear_combination hl + hr
  apply (div_le_iff₀' hb).mp
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum (fun i _ => hi i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,hks,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linear_combination hc

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weight268
