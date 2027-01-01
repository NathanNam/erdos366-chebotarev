import SK770End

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
variable {D : Type} [LinearOrder D] [Fintype D] (x d e : D → ℝ) {r : ℝ}
attribute [local instance] Fintype.toLocallyFiniteOrder
set_option maxHeartbeats 2400000
set_option maxRecDepth 17000

def right771 (i : D) :=
  ∑ j ∈ (univ.filter (i < ·)), d j / (x j - x i + ∑ k ∈ Icc i j, d k)

def reverse771 (i : Dᵒᵈ) := -x i

def balance771 (i : D) :=
  1 + right771 x d i + right771 (reverse771 x) d (OrderDual.toDual i)

theorem identify771 (i : D) :
    right771 x d i = ∑ j ∈ (univ.filter (i < ·)), piece770 x d ((univ.filter (i < ·))) (d i) (x i) j := by
  refine sum_congr rfl fun j hj => ?_
  have h := (mem_filter.mp hj).2
  have hI : Icc i j = insert i (((univ.filter (i < ·))).filter (· ≤ j)) := by
    ext k
    simp only [mem_Icc,mem_insert,mem_filter,mem_univ,true_and]
    constructor
    · intro hk
      exact hk.1.eq_or_lt.elim (fun hki => Or.inl hki.symm) (fun hki => Or.inr ⟨hki,hk.2⟩)
    rintro (rfl | hk)
    · exact ⟨le_rfl,h.le⟩
    exact ⟨hk.1.le,hk.2⟩
  have hn : i ∉ ((univ.filter (i < ·))).filter (· ≤ j) := by simp
  rw [hI,sum_insert hn,piece770]
  ring

theorem half771 (hr : 1 < r) (hx : Monotone x)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hde : ∀ i, d i ≤ r * e i) (hed : ∀ i, e i ≤ r * d i)
    (i : D) :
    right771 x e i - r * right771 x d i < (r-1)/2 := by
  rcases ((univ.filter (i < ·))).eq_empty_or_nonempty with h|h
  · simp only [right771,h,sum_empty,mul_zero,sub_zero]
    linarith only [hr]
  have h₁ : 1 ≤ r*(e i/d i) := by
    rw [← mul_div_assoc]
    exact (one_le_div (hd i)).mpr (hde i)
  rw [identify771,identify771,mul_sum,← sum_sub_distrib]
  exact ((side770 x d e hr hx hd he hde hed ((univ.filter (i < ·))) (d i) (e i) (x i)
    (hd i) (he i) (hde i) (fun j hj => hx ((mem_filter.mp hj).2).le)).2 h).trans_le
      (ceiling768 hr h₁).2

theorem contract771 (hr : 1 < r) (hx : Monotone x)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hde : ∀ i, d i ≤ r * e i) (hed : ∀ i, e i ≤ r * d i)
    (i : D) :
    balance771 x e i < r * balance771 x d i := by
  have hx' : Monotone (reverse771 x) := fun i j h => neg_le_neg (@hx j i h)
  have h₀ := half771 x d e hr hx hd he hde hed i
  have h₁ := half771 (reverse771 x) d e hr hx' hd he hde hed (OrderDual.toDual i)
  unfold balance771
  linarith only [h₀,h₁]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.right771
#print axioms Erdos366.Skeleton.Neutral.reverse771
#print axioms Erdos366.Skeleton.Neutral.balance771
#print axioms Erdos366.Skeleton.Neutral.identify771
#print axioms Erdos366.Skeleton.Neutral.half771
#print axioms Erdos366.Skeleton.Neutral.contract771
