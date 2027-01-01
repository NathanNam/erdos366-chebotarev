import SK774End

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
variable {D : Type} [LinearOrder D] [Fintype D] (x d : D → ℝ)
attribute [local instance] Fintype.toLocallyFiniteOrder
set_option maxHeartbeats 3000000

def span775 (i j : D) := ∑ k ∈ Icc (min i j) (max i j), d k

def pressure775 (i : D) :=
  ∑ j, d j / (|x j - x i| + span775 d i j)

theorem orientation775 (i : D) :
    right771 x d i = ∑ j, if i < j then
      d j / (x j - x i + ∑ k, if i ≤ k ∧ k ≤ j then d k else 0) else 0 := by
  have hj (j : D) : univ.filter (fun k => i ≤ k ∧ k ≤ j) = Icc i j := by ext; simp
  simp only [← sum_filter,hj,right771]

theorem formula775 (hx : Monotone x) (hd : ∀ i, 0 < d i) (i : D) :
    balance771 x d i = pressure775 x d i := by
  rw [balance771,orientation775 x d i]
  have ht : (1:ℝ) = ∑ j : D, if i = j then (1:ℝ) else 0 := by simp
  have he : right771 (reverse771 x) d (OrderDual.toDual i) =
      ∑ j : D, if j < i then
        d j / (x i - x j + ∑ k, if j ≤ k ∧ k ≤ i then d k else 0) else 0 := by
    refine (orientation775 (D:=Dᵒᵈ) (reverse771 x) d (OrderDual.toDual i)).trans ?_
    change (∑ j : D, if j < i then
        d j / (-x j - -x i + ∑ k, if k ≤ i ∧ j ≤ k then d k else 0) else 0) = _
    refine sum_congr rfl fun j _ => ?_
    rw [show -x j - -x i = x i - x j by ring]
    have hab (k : D) : k ≤ i ∧ j ≤ k ↔ j ≤ k ∧ k ≤ i := and_comm
    simp only [hab]
  rw [he,ht,← sum_add_distrib,← sum_add_distrib,pressure775]
  refine sum_congr rfl fun j _ => ?_
  have hc (a b : D) : univ.filter (fun k => a ≤ k ∧ k ≤ b) = Icc a b := by ext; simp
  rcases lt_trichotomy i j with h|h|h
  · simp only [ite_eq_right h.ne,ite_eq_left h,ite_eq_right h.not_gt,zero_add,add_zero,
      abs_of_nonneg (sub_nonneg.mpr (hx h.le)),span775,min_eq_left h.le,max_eq_right h.le,
      ← sum_filter,hc]
  · subst j
    simp [span775,(hd i).ne']
  · rw [abs_sub_comm]
    simp only [ite_eq_right h.ne',ite_eq_right h.not_gt,ite_eq_left h,zero_add,
      abs_of_nonneg (sub_nonneg.mpr (hx h.le)),span775,min_eq_right h.le,max_eq_left h.le,
      ← sum_filter,hc]

theorem simultaneous775 (hx : Monotone x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : D → ℝ, (∀ i, 0 < d i ∧ d i ≤ δ) ∧ ∀ i, d i * pressure775 x d i = δ := by
  obtain ⟨d,hd,h⟩ := balanced774 x hx hδ
  exact ⟨d,hd,fun i => by rw [← formula775 x d hx (fun j => (hd j).1) i,h i]⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.span775
#print axioms Erdos366.Skeleton.Neutral.pressure775
#print axioms Erdos366.Skeleton.Neutral.orientation775
#print axioms Erdos366.Skeleton.Neutral.formula775
#print axioms Erdos366.Skeleton.Neutral.simultaneous775
