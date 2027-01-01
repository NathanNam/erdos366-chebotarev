import SK154Order
import AK21Offsets

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField OAI.NumberTheory.Beal
open Erdos366.ManyBlocks Erdos366.BlockFlag Erdos366.TwoBlocks Erdos366.HeadBlock

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 7500

open Global366 Global366.SlotEnergy
variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

/-- Compress possibly sparse prescribed priorities without splitting any block. -/
def rank182 : Option S ≃ Fin (Fintype.card (Option S)) :=
  (rankEnumeration d.form.priority).choose

theorem rankLt182 (i j : Option S) :
    rank182 d i < rank182 d j ↔ d.form.priority i < d.form.priority j := by
  have h : ∀ r s, d.form.priority r < d.form.priority s → rank182 d r < rank182 d s :=
    (rankEnumeration d.form.priority).choose_spec
  refine ⟨fun hij => ?_, h i j⟩
  rcases le_or_gt (d.form.priority j) (d.form.priority i) with le | gt
  · rcases le.eq_or_lt with eq | lt
    · exact (hij.ne (congrArg (rank182 d) (d.form.unique eq).symm)).elim
    · exact (hij.not_ge (h j i lt).le).elim
  · exact gt

def offset182 (t : Option S → ℝ) (i : ℕ) : ℝ :=
  if h : i < Fintype.card (Option S) then t ((rank182 d).symm ⟨i,h⟩) else 0

theorem offsetAt182 (t : Option S → ℝ) (i : Option S) :
    offset182 d t (rank182 d i).val = t i := by
  simp only [offset182, dite_eq_left (rank182 d i).isLt, Fin.eta, Equiv.symm_apply_apply]

variable [IsGalois ℚ E] (b : Stage d)

def blockOrder182 (j : Fin (Fintype.card (Coord n S))) : ℕ :=
  (rank182 d (SlotEnergy.block (b.yOrd.symm j))).val

theorem blockMono182 (ho : ordered d b) : Monotone (blockOrder182 d b) := by
  intro i j hij
  by_contra! h
  have h' := (rankLt182 d _ _).mp
    (show rank182 d (SlotEnergy.block (b.yOrd.symm j)) <
          rank182 d (SlotEnergy.block (b.yOrd.symm i)) from h)
  have h'' := ho.1 _ _ h'
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h''
  exact hij.not_gt h''

theorem offsetGaps182 (t : Option S → ℝ) {M : ℝ} (hg : gaps d b M t) :
    Erdos366.Split.Gaps (Fintype.card (Option S)) M (offset182 d t) := by
  intro i hi
  let u := (rank182 d).symm ⟨i,Nat.lt_of_succ_lt hi⟩
  let v := (rank182 d).symm ⟨i+1,hi⟩
  have h : d.form.priority u < d.form.priority v := by
    rw [← rankLt182]
    simp only [u,v,Equiv.apply_symm_apply]
    exact Nat.lt_succ_self i
  rw [offset182,offset182,dite_eq_left (Nat.lt_of_succ_lt hi),dite_eq_left hi]
  exact (hg u (t v) (Or.inr ⟨v,h,rfl⟩)).1.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rank182
#print axioms Erdos366.Skeleton.Neutral.rankLt182
#print axioms Erdos366.Skeleton.Neutral.offset182
#print axioms Erdos366.Skeleton.Neutral.offsetAt182
#print axioms Erdos366.Skeleton.Neutral.blockOrder182
#print axioms Erdos366.Skeleton.Neutral.blockMono182
#print axioms Erdos366.Skeleton.Neutral.offsetGaps182
