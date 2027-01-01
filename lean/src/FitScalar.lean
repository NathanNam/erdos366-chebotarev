import FitLimits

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

/-- Earlier blocks do not affect the scalar coordinate. Its coordinate
column lies in the permitted slice and attains the unit upper bound. -/
theorem scalar_peak (d : Presentation x y P S L n) (s : S) :
    targetPeak d (some s) (scalarCoord s) (fun _ => True) = 1 := by
  have dot (w : Coord n S → ℂ) :
      (∑ j, scalarCoord s j * w j) = w (.inr s) := by
    simp [scalarCoord, ite_mul]
  unfold targetPeak peak
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨scalarCoord s, ?_, ⟨?_, trivial⟩, ?_⟩
    · simp [qHex, dualSquare, unhexCol, symCol, scalarCoord, apply_ite]
    · intro j hj
      have hne : j ≠ .inr s := by
        rintro rfl
        exact lt_irrefl _ hj
      simp [scalarCoord, hne]
    · rw [dot]
      simp [scalarCoord]
  · rintro v ⟨w, hw, _, rfl⟩
    rw [dot]
    have hl : ‖w (.inr s)‖ ^ 2 ≤ qHex w :=
      le_trans (Finset.single_le_sum (f := fun i => ‖unhexCol w i‖^2)
        (fun i _ => sq_nonneg _) (mem_univ (.inr s))) (dualSquare_ge (unhexCol w))
    nlinarith

end
end Erdos366.GraphFit

#print axioms Erdos366.GraphFit.scalar_peak
