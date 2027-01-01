import FitEnd

/-! An explicit column attaining the weighted coordinate maximum. -/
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



def radius (i : Fin (n+1)) := (Real.sqrt (n.choose i.val))⁻¹

def axis (i : Fin (n+1)) : Coord n S → ℂ :=
  Sum.elim (fun j => if i = j then (radius i : ℂ) else 0) (fun _ => 0)

theorem weight_pos (i : Fin (n+1)) : (0:ℝ) < n.choose i.val := by
  exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt)

theorem radius_pos (i : Fin (n+1)) : 0 < radius i :=
  inv_pos.mpr (Real.sqrt_pos.mpr (weight_pos i))

theorem axis_unit (i : Fin (n+1)) : dualSquare (axis (S:=S) i) = 1 := by
  have h := weight_pos i
  unfold dualSquare
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp only [axis,Sum.elim_inl,ite_true,Complex.norm_real,Real.norm_of_nonneg (radius_pos i).le,
      Sum.elim_inr,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero,add_zero]
    rw [radius,inv_pow,Real.sq_sqrt h.le,mul_inv_cancel₀ h.ne']
  · intro j _ hji
    simp [axis,Ne.symm hji]

theorem coordinate_le (i : Fin (n+1)) {w : Coord n S → ℂ}
    (h : dualSquare w ≤ 1) : ‖w (.inl i)‖ ≤ radius i := by
  have hp := weight_pos i
  have e : (n.choose i.val : ℝ) * ‖w (.inl i)‖^2 ≤ 1 := by
    rw [dualSquare_eq] at h
    exact (single_le_sum (f := fun j => coordWeight j * ‖w j‖^2)
      (fun j _ => mul_nonneg (coordWeight_pos j).le (sq_nonneg _)) (mem_univ (.inl i))).trans h
  rw [radius, ← one_div, le_div_iff₀ (Real.sqrt_pos.mpr hp)]
  have hx : (‖w (.inl i)‖ * Real.sqrt (n.choose i.val))^2 ≤ 1 := by
    rw [mul_pow,Real.sq_sqrt hp.le,mul_comm]
    exact e
  nlinarith

theorem peak_log_formula (i : Fin (n+1)) (l : ℝ) (hl : 0 < l) :
    let t := ‖(l:ℂ)^i.val * (l:ℂ)⁻¹^(n-i.val)‖ * radius i
    0 < t ∧ Real.log t = gs n (Real.log l) i.val := by
  simp only [norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hl.le]
  refine ⟨mul_pos (by positivity) (radius_pos i), ?_⟩
  rw [radius,← div_eq_mul_inv,tensor_log_formula (Nat.lt_succ_iff.mp i.isLt) hl]

end
end Erdos366.GraphFit

#print axioms Erdos366.GraphFit.axis_unit
#print axioms Erdos366.GraphFit.coordinate_le
#print axioms Erdos366.GraphFit.peak_log_formula
