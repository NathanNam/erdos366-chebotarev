import FitFlags
namespace Erdos366.GraphFit
open Erdos366.DMap
open Global366 Global366.SlotEnergy Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange
open Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith NumberField
open Profile366 Weighted93 Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 15000

open Erdos366.DMapCheck Filter
open scoped Topology ComplexConjugate

variable {F : Type} [Field F] [NumberField F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]


private def idFlag : Fontaine93.Flag := ⟨1,0,0,1,by decide⟩

omit [Fintype S] in
private theorem id_flag_row (i : Fin (n+1)) :
    flagRow (S := S) idFlag i = symCoord i := by
  funext j
  cases j with
  | inr _ => simp [flagRow, symCoord]
  | inl k =>
    simp only [flagRow, idFlag, Sum.elim_inl, Int.cast_one, Int.cast_zero, entry_one,
      symCoord, Sum.inl.injEq]
    simp [Fin.val_inj, eq_comm]

private theorem coord_dot (i : Fin (n+1)) (w : Coord n S → ℂ) :
    (∑ j, symCoord i j * w j) = w (.inl i) := by
  simp [symCoord]

theorem gs_sum_all (n : ℕ) (x : ℝ) :
    (∑ i : Fin (n+1), gs n x i.val) = gram n := by
  rw [Fin.sum_univ_eq_sum_range (gs n x)]
  have hr : (∑ i ∈ range (n+1), gs n x (n-i)) = ∑ i ∈ range (n+1), gs n x i := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect (gs n x) (n+1)
  have h : (∑ i ∈ range (n+1), gs n x i) + (∑ i ∈ range (n+1), gs n x (n-i)) =
      2*gram n := by
    rw [← sum_add_distrib,gram,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold gs
    rw [Nat.cast_sub hi',Nat.choose_symm hi']
    ring
  rw [hr] at h
  linarith only [h]

theorem sym_target (d : Presentation x y P S L n) (hh : FlagFormula d) :
    (∀ i : Fin (n+1), 0 < targetPeak d none (symCoord i)
      (fun w => ∀ j : Fin (n+1), i < j → w (.inl j) = 0)) ∧
    (∑ i : Fin (n+1), Real.log (targetPeak d none (symCoord i)
      (fun w => ∀ j : Fin (n+1), i < j → w (.inl j) = 0))) = gram n := by
  have hx := hh idFlag
  simp only [id_flag_row, coord_dot] at hx
  refine ⟨fun i => (hx i).1, ?_⟩
  rw [← gs_sum_all n (flagHeight idFlag)]
  exact sum_congr rfl fun i _ => (hx i).2

end
end Erdos366.GraphFit
#print axioms Erdos366.GraphFit.gs_sum_all
#print axioms Erdos366.GraphFit.sym_target

