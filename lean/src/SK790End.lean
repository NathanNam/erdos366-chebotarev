import SK789End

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


open Finset Erdos366.Register Erdos366.A6
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
variable {h : ℕ} (s : Spacing.Data (h+1)) (d : Fin h → ℝ)

def shift790 (i : Fin (h+1)) :=
  pad789 d i - ∑ j : Fin h, if cut789 s j < 0 then d j else 0

theorem strict790 : StrictMono s.b := fun _ j hij =>
  (order784 s hij).trans_lt (s.width j)

theorem side790 (hd : ∀ j, 0 < d j) (i : Fin (h+1)) :
    (s.b i + shift790 s d i < 0 ∧ s.b i < 0) ∨ (0 < s.a i + shift790 s d i ∧ 0 < s.a i) := by
  rcases s.side i with hi|hi
  · have hu : shift790 s d i ≤ 0 := by
      refine sub_nonpos.mpr (sum_le_sum fun j _ => ?_)
      by_cases hj : j.castSucc < i
      · have hz : cut789 s j < 0 := (strict790 s hj).trans hi
        rw [ite_eq_left hj,ite_eq_left hz]
      · rw [ite_eq_right hj]
        split <;> first | exact le_rfl | exact (hd j).le
    exact Or.inl ⟨add_neg_of_neg_of_nonpos hi hu,hi⟩
  · have hl : 0 ≤ shift790 s d i := by
      refine sub_nonneg.mpr (sum_le_sum fun j _ => ?_)
      by_cases hz : cut789 s j < 0
      · have hj : j.castSucc < i := (strict790 s).lt_iff_lt.mp (hz.trans (hi.trans (s.width _)))
        rw [ite_eq_left hj,ite_eq_left hz]
      · rw [ite_eq_right hz]
        split <;> first | exact le_rfl | exact (hd j).le
    exact Or.inr ⟨add_pos_of_pos_of_nonneg hi hl,hi⟩

theorem separated790 (hd : ∀ j, 0 < d j) {i j : Fin (h+1)} (hij : i < j) :
    s.b i + shift790 s d i < s.a j + shift790 s d j := by
  have hm : StrictMono (pad789 d) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun n => ?_
    rw [padStep789]
    exact lt_add_of_pos_right _ (hd n)
  apply add_lt_add_of_le_of_lt (order784 s hij)
  unfold shift790
  linarith only [hm hij]

def spaced790 (hd : ∀ j, 0 < d j) : Bands (Fin (h+1)) where
  a i := s.a i + shift790 s d i
  b i := s.b i + shift790 s d i
  width i := add_lt_add_of_lt_of_le (s.width i) le_rfl
  side i := (side790 s d hd i).imp And.left And.left
  sep := fun {_ _} hij => separated790 s d hd hij

theorem match790 (hd : ∀ j, 0 < d j) (i : Fin (h+1)) :
    ((spaced790 s d hd).b i < 0 ↔ s.b i < 0) ∧ (spaced790 s d hd).m i = s.m i := by
  constructor
  · rcases side790 s d hd i with hi|hi
    · exact iff_of_true hi.1 hi.2
    · exact iff_of_false (hi.1.trans ((spaced790 s d hd).width i)).not_gt (hi.2.trans (s.width i)).not_gt
  · simp only [Bands.m,Spacing.Data.m,spaced790]; ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shift790
#print axioms Erdos366.Skeleton.Neutral.strict790
#print axioms Erdos366.Skeleton.Neutral.side790
#print axioms Erdos366.Skeleton.Neutral.separated790
#print axioms Erdos366.Skeleton.Neutral.spaced790
#print axioms Erdos366.Skeleton.Neutral.match790
