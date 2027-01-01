import SK393Ball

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


open Matrix
variable {L D : Type} [Field L] [DecidableEq D] (v : AbsoluteValue L ℝ)
    {b c g : ℝ} (hb : 0 < b)
set_option maxHeartbeats 6800000
set_option maxRecDepth 13000

def scores700 (b c : ℝ) (w : D → ℝ) (M : Matrix D D L) : Prop :=
  (∀ i, v (M i i) = Real.exp (-(w i / b))) ∧
    ∀ i j, i ≠ j → v (M i j) ≤ Real.exp (-((max (w i) (w j) - c)/b))

def reduce700 (M : Matrix D D L) (p : D) : Matrix D D L := fun i j =>
  if i = p ∨ j = p then (if i = j then M i i else 0)
  else M i j - (M i p / M p p) * M p j

include hb in
theorem ratio700 {x p : ℝ} {a d₀ : L}
    (ha : v a ≤ Real.exp (-((x-c)/b))) (hd : v d₀ = Real.exp (-(p/b)))
    (hg : p+g ≤ x) : v (a/d₀) ≤ Real.exp (-((g-c)/b)) := by
  rw [map_div₀,hd,div_le_iff₀ (Real.exp_pos _),← Real.exp_add]
  refine ha.trans (Real.exp_le_exp.mpr ?_)
  rw [← neg_add,← add_div]
  exact neg_le_neg (div_le_div_of_nonneg_right (by linarith) hb.le)

include hb in
theorem gain700 {x y p : ℝ} {a d₀ t : L}
    (ha : v a ≤ Real.exp (-((x-c)/b))) (ht : v t ≤ Real.exp (-((y-c)/b)))
    (hd : v d₀ = Real.exp (-(p/b))) (hx : p+g ≤ x) (hy : p+g ≤ y) :
    v (a/d₀*t) ≤ Real.exp (-((max x y + (g-2*c))/b)) := by
  rw [map_mul,map_div₀,hd]
  refine (mul_le_mul (div_le_div_of_nonneg_right ha (Real.exp_pos _).le)
    ht (v.nonneg _) (by positivity)).trans ?_
  rw [← Real.exp_sub,← Real.exp_add,Real.exp_le_exp]
  have h : max x y + (g-2*c) ≤ (x-c) - p + (y-c) := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc
    _ = -(((x-c) - p + (y-c))/b) := by ring
    _ ≤ _ := neg_le_neg (div_le_div_of_nonneg_right h hb.le)

include hb in
theorem pivot700 (hu : IsNonarchimedean v) (hc : 0 ≤ c) (hg : 2*c < g)
    (w : D → ℝ) (M : Matrix D D L) (p : D) (hM : scores700 v b c w M)
    (hp : ∀ i, i ≠ p → M i p ≠ 0 ∨ M p i ≠ 0 → w p + g ≤ w i) :
    scores700 v b c w (reduce700 M p) ∧
      ∀ i, i ≠ p →
        v (M i p / M p p) ≤ Real.exp (-((g-c)/b)) ∧
        v (M p i / M p p) ≤ Real.exp (-((g-c)/b)) := by
  have leg (i : D) (hi : i ≠ p) :
      v (M i p) ≤ Real.exp (-((w i-c)/b)) ∧ v (M p i) ≤ Real.exp (-((w i-c)/b)) := by
    have h := hM.2 i p hi
    have k := hM.2 p i hi.symm
    rw [max_comm] at k
    have hh : Real.exp (-((max (w i) (w p)-c)/b)) ≤ Real.exp (-((w i-c)/b)) :=
      Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
        (sub_le_sub_right (le_max_left ..) _) hb.le))
    exact ⟨h.trans hh,k.trans hh⟩
  have hcor (i j : D) (hi : i ≠ p) (hj : j ≠ p) :
      v (M i p / M p p * M p j) ≤ Real.exp (-((max (w i) (w j) + (g-2*c))/b)) := by
    by_cases ha : M i p = 0
    · rw [ha,zero_div,zero_mul,map_zero]
      exact (Real.exp_pos _).le
    by_cases ht : M p j = 0
    · rw [ht,mul_zero,map_zero]
      exact (Real.exp_pos _).le
    exact gain700 v hb (leg i hi).1 (leg j hj).2 (hM.1 p)
      (hp i hi (.inl ha)) (hp j hj (.inr ht))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    by_cases hi : i = p
    · simp only [reduce700,hi,ite_true,true_or]
      exact hM.1 p
    have h := hcor i i hi hi
    rw [max_self] at h
    have hlt : v (-(M i p / M p p * M p i)) < v (M i i) := by
      rw [v.map_neg,hM.1]
      refine h.trans_lt ?_
      rw [Real.exp_lt_exp,neg_lt_neg_iff]
      exact (div_lt_div_iff_of_pos_right hb).mpr (by linarith)
    rw [reduce700,ite_eq_right (not_or.mpr ⟨hi,hi⟩),sub_eq_add_neg]
    exact (hu.add_eq_left_of_lt v.map_neg hlt).trans (hM.1 i)
  · intro i j hij
    rw [reduce700]
    split
    · rw [map_zero]
      exact (Real.exp_pos _).le
    · rename_i h
      rw [sub_eq_add_neg]
      apply (hu _ _).trans
      rw [v.map_neg]
      refine max_le (hM.2 _ _ hij)
        ((hcor i j (not_or.mp h).1 (not_or.mp h).2).trans ?_)
      rw [Real.exp_le_exp,neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (by linarith) hb.le
  · intro i hi
    by_cases h : M i p ≠ 0 ∨ M p i ≠ 0
    · exact ⟨ratio700 v hb (leg i hi).1 (hM.1 p) (hp i hi h),
        ratio700 v hb (leg i hi).2 (hM.1 p) (hp i hi h)⟩
    push Not at h
    rw [h.1,h.2,zero_div,map_zero]
    exact ⟨(Real.exp_pos _).le,(Real.exp_pos _).le⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scores700
#print axioms Erdos366.Skeleton.Neutral.reduce700
#print axioms Erdos366.Skeleton.Neutral.ratio700
#print axioms Erdos366.Skeleton.Neutral.gain700
#print axioms Erdos366.Skeleton.Neutral.pivot700
