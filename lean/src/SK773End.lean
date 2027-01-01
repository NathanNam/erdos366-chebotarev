import SK771End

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


open Finset
variable {D : Type} [LinearOrder D] [Fintype D] (x : D → ℝ)
attribute [local instance] Fintype.toLocallyFiniteOrder
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000

theorem denom773 (hx : Monotone x) (d : D → ℝ) (hd : ∀ i, 0 < d i)
    {i j : D} (h : i < j) :
    d j ≤ x j - x i + ∑ k ∈ Icc i j, d k := by
  exact (single_le_sum (f:=d) (fun k _ => (hd k).le)
    (mem_Icc.mpr ⟨h.le,le_rfl⟩)).trans (le_add_of_nonneg_left (sub_nonneg.mpr (hx h.le)))

theorem bound773 (hx : Monotone x) (d : D → ℝ) (hd : ∀ i, 0 < d i) (i : D) :
    0 ≤ right771 x d i ∧ right771 x d i ≤ (Fintype.card D : ℝ) := by
  unfold right771
  constructor
  · exact sum_nonneg fun j hj =>
      div_nonneg (hd j).le ((hd j).le.trans (denom773 x hx d hd ((mem_filter.mp hj).2)))
  calc
    _ ≤ ∑ _j ∈ (univ.filter (i < ·)), (1:ℝ) := by
      refine sum_le_sum fun j hj => ?_
      have h := denom773 x hx d hd ((mem_filter.mp hj).2)
      exact (div_le_one ((hd j).trans_le h)).mpr h
    _ = (((univ.filter (i < ·))).card : ℝ) := by simp
    _ ≤ _ := Nat.cast_le.mpr (card_le_univ _)

theorem full773 (hx : Monotone x) (d : D → ℝ) (hd : ∀ i, 0 < d i) (i : D) :
    1 ≤ balance771 x d i ∧ balance771 x d i ≤ 1 + 2 * (Fintype.card D : ℝ) := by
  have hx' : Monotone (reverse771 x) := fun i j h => neg_le_neg (@hx j i h)
  obtain ⟨h₁,h₂⟩ := bound773 x hx d hd i
  obtain ⟨h₃,h₄⟩ := bound773 (reverse771 x) hx' d hd (OrderDual.toDual i)
  change _ ≤ (Fintype.card D : ℝ) at h₄
  unfold balance771
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem continuous773 (hx : Monotone x) (S : Set (D → ℝ)) (hp : ∀ d ∈ S, ∀ i, 0 < d i) (i : D) :
    ContinuousOn (fun d => right771 x d i) S := by
  unfold right771
  refine continuousOn_finsetSum _ fun j hj => ?_
  refine (continuous_apply j).continuousOn.div ?_ ?_
  · exact continuousOn_const.add (continuousOn_finsetSum _ fun k _ => (continuous_apply k).continuousOn)
  · intro d hd
    exact ((hp d hd j).trans_le (denom773 x hx d (hp d hd) ((mem_filter.mp hj).2))).ne'

theorem continuousBalance773 (hx : Monotone x) (S : Set (D → ℝ))
    (hp : ∀ d ∈ S, ∀ i, 0 < d i) (i : D) :
    ContinuousOn (fun d => balance771 x d i) S := by
  have hx' : Monotone (reverse771 x) := fun i j h => neg_le_neg (@hx j i h)
  exact (continuousOn_const.add (continuous773 x hx S hp i)).add
    (continuous773 (reverse771 x) hx' S hp (OrderDual.toDual i))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.denom773
#print axioms Erdos366.Skeleton.Neutral.bound773
#print axioms Erdos366.Skeleton.Neutral.full773
#print axioms Erdos366.Skeleton.Neutral.continuous773
#print axioms Erdos366.Skeleton.Neutral.continuousBalance773
