import SK149End
import FitComplete

/-! Enumerate the blocks by their prescribed priorities, the symmetric
columns by decreasing exponent, and the difference rows before all columns. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000

theorem rankEnumeration {A : Type} [Fintype A] (r : A → ℕ) :
    ∃ e : A ≃ Fin (Fintype.card A), ∀ i j, r i < r j → e i < e j := by
  let t : A → ℕ ×ₗ Fin (Fintype.card A) := fun i => toLex (r i, Fintype.equivFin A i)
  have hi : Function.Injective t := by
    intro i j he
    exact (Fintype.equivFin A).injective (congrArg (fun z => (ofLex z).2) he)
  let _ : LinearOrder A := LinearOrder.lift' t hi
  let e := (Fintype.orderIsoFinOfCardEq A rfl).symm
  refine ⟨e.toEquiv, fun i j h => e.strictMono ?_⟩
  change t i < t j
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

def stageRank (j : Coord n S) : ℕ :=
  d.form.priority (block j) * (n+1) +
    Sum.elim (fun i : Fin (n+1) => n-i.val) (fun _ => 0) j

theorem stageRank_prior (i j : Coord n S)
    (h : d.form.priority (block i) < d.form.priority (block j)) :
    stageRank d i < stageRank d j := by
  have hh := Nat.mul_le_mul_right (n+1) (show d.form.priority (block i) + 1 ≤
    d.form.priority (block j) from h)
  rw [Nat.add_mul,one_mul] at hh
  unfold stageRank
  cases i <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> omega

theorem stageRank_rev (i j : Fin (n+1)) (h : i < j) :
    stageRank d (.inl j) < stageRank d (.inl i) := by
  simp only [stageRank,block,Sum.elim_inl]
  omega

def stageYOrder : Coord n S ≃ Fin (Fintype.card (Coord n S)) :=
  (rankEnumeration (stageRank d)).choose

def stageXOrder : Padded d ≃ Fin (Fintype.card (Padded d)) :=
  Fintype.equivFin _

def stageOrdinal : Current d ≃ TestIndex d :=
  ((stageXOrder d).sumCongr (stageYOrder d)).trans
    (finSumFinEquiv.trans (finCongr Fintype.card_sum.symm))

theorem stageOrdinal_lt (i j : Current d) :
    stageOrdinal d i < stageOrdinal d j ↔
      pureBefore d (stageXOrder d) (stageYOrder d) i j := by
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      change (stageXOrder d a).val < (stageXOrder d b).val ↔ _
      exact Iff.rfl
    | inr b =>
      change (stageXOrder d a).val < Fintype.card (Padded d) + (stageYOrder d b).val ↔ True
      exact iff_true_intro ((stageXOrder d a).isLt.trans_le (Nat.le_add_right _ _))
  | inr a =>
    cases j with
    | inl b =>
      change Fintype.card (Padded d) + (stageYOrder d a).val < (stageXOrder d b).val ↔ False
      exact iff_false_intro (not_lt_of_ge ((stageXOrder d b).isLt.le.trans (Nat.le_add_right _ _)))
    | inr b =>
      change Fintype.card (Padded d) + (stageYOrder d a).val <
        Fintype.card (Padded d) + (stageYOrder d b).val ↔
        (stageYOrder d a).val < (stageYOrder d b).val
      omega

theorem stageOrdinal_read (i j : TestIndex d) :
    i < j ↔ pureBefore d (stageXOrder d) (stageYOrder d)
      ((stageOrdinal d).symm i) ((stageOrdinal d).symm j) := by
  rw [← stageOrdinal_lt,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end
end Erdos366.Skeleton.Neutral
