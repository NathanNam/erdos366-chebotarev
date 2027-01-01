import FlagAxis
import FlagCoordinates

/-! Exact constrained maximum for every symmetric degree, row and priority. -/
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



variable (d : Presentation x y P S L n)

theorem flag_peak_eq {f : Fontaine93.Flag} {l : ℝ} {z u₁ u₂ v₁ v₂ : ℂ}
    (h : flagFrame f l z u₁ u₂ v₁ v₂) (i : Fin (n+1)) :
    targetPeak d none (flagRow f i)
      (fun w => ∀ j : Fin (n+1), i < j → (∑ k, flagRow f j k * w k) = 0) =
      ‖(l:ℂ)^i.val * (l:ℂ)⁻¹^(n-i.val)‖ * radius i := by
  unfold targetPeak peak
  apply IsGreatest.csSup_eq
  constructor
  · have ht : ∀ j : Fin (n+1), i < j → axis (S:=S) i (.inl j) = 0 :=
      fun j hj => by simp [axis,hj.ne]
    refine ⟨back u₁ u₂ v₁ v₂ (axis i), ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [← turn_metric h, turn_back h, axis_unit]
    · intro j hj
      cases j with
      | inl j => exact (lt_irrefl _ hj).elim
      | inr s => rfl
    · intro j hj
      rw [flag_dot h,turn_back h]
      exact triangular_zero l z _ i ht j hj
    · rw [flag_dot h,turn_back h,triangular_diag l z _ i ht,norm_mul]
      simp [axis,Real.norm_of_nonneg (radius_pos i).le]
  · rintro v ⟨w,hw,⟨_,hw'⟩,rfl⟩
    simp_rw [flag_dot h] at hw'
    rw [flag_dot h,triangular_eval l h.pos z _ i hw',norm_mul]
    exact mul_le_mul_of_nonneg_left (coordinate_le i (by rw [turn_metric h]; exact hw))
      (norm_nonneg _)

theorem flag_formula : FlagFormula d := by
  intro f i
  obtain ⟨z,u₁,u₂,v₁,v₂,h⟩ := flag_adapted f
  dsimp only
  rw [flag_peak_eq d (f:=f) h i]
  simpa only [Real.log_exp] using peak_log_formula i _ h.pos


end
end Erdos366.GraphFit


#print axioms Erdos366.GraphFit.flag_peak_eq
#print axioms Erdos366.GraphFit.flag_formula
