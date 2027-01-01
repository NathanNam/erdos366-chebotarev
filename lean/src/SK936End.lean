import SK933End
import SK935End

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


open Real Profile
variable {D : Type} [Fintype D] (l w : D → ℝ) {R r₀ a : ℝ}
set_option maxHeartbeats 4900000
set_option maxRecDepth 27000

def low936 (R r₀ a : ℝ) (i : D) (r : ℝ) :=
  if r₀ ≤ r then a + R * rank933 l i / r else 0

theorem radial936 (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ a) (i : D) :
    Radial 0 (low936 l R r₀ a i) := by
  have hn := mul_nonneg hr.le (rankBounds933 l i).1
  refine ⟨Measurable.ite measurableSet_Ici (measurable_const.add (measurable_const.div measurable_id'))
    measurable_const,?_,⟨a + R * rank933 l i / r₀,?_⟩,?_⟩
  · intro r h
    unfold low936
    split
    · exact add_nonneg ha (div_nonneg hn h.le)
    exact le_rfl
  · intro r _
    unfold low936
    split
    · exact add_le_add le_rfl (div_le_div_of_nonneg_left hn h₀ ‹_›)
    exact add_nonneg ha (div_nonneg hn h₀.le)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h₀)] with r h
  exact ite_eq_right (not_le.mpr h)

def safe936 (R : ℝ) (k i : D) :=
  if k = i then w i else max (w k) (w i) - R

omit [Fintype D] in
theorem positive936 (hp : ∀ i, R < w i) (hr : 0 < R) (k i : D) :
    0 < safe936 w R k i := by
  unfold safe936
  split
  · exact hr.trans (hp i)
  exact sub_pos.mpr ((hp i).trans_le (le_max_right ..))

theorem pull936 (hi : Function.Injective l) (hr : 0 < R)
    (hw : ∀ i j, l i < l j → w i + R * ((Fintype.card D : ℝ) + 1) ≤ w j)
    (hp : ∀ i, R < w i) (k i : D) (r : ℝ) (h : 0 < r) :
    low936 l R r₀ a k r - safe936 w R k i / r ≤
      max 0 (low936 l R r₀ a i r - w i / r) := by
  by_cases e : k = i
  · subst k
    rw [safe936,ite_eq_left rfl]
    exact le_max_right ..
  have h₁ := score933 l w hi hr hw k i e
  rw [safe936,ite_eq_right e,low936,low936]
  split
  · apply le_max_of_le_right
    field_simp
    linarith only [h₁]
  · exact le_max_of_le_left (sub_nonpos.mpr (div_nonneg
      (sub_nonneg.mpr ((hp i).le.trans (le_max_right ..))) h.le))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.low936
#print axioms Erdos366.Skeleton.Neutral.radial936
#print axioms Erdos366.Skeleton.Neutral.safe936
#print axioms Erdos366.Skeleton.Neutral.positive936
#print axioms Erdos366.Skeleton.Neutral.pull936
