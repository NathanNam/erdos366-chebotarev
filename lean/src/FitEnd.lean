import FitMain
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

variable (d : Presentation x y P S L n) {A : Residual F n S} {g : ℕ → Padding d}


theorem fit_of_flag [IsGalois ℚ F] (hi : Imaginary F) (hw : Wdata x y T)
    (hn : 0 < n) (he : Even n) (hh : FlagFormula d)
    {ρ : ℝ} (hρ : 0 < ρ) : Fit d T ρ := by
  obtain ⟨A,ha,hq⟩ := residual_exists d hi
  obtain ⟨g,hg⟩ := integral_padding d A ha
  exact fit_of_centered d T hg hn (centered_limit d hh (uniform_metric d hg hq) hw he) hρ

/-- It suffices to evaluate the fixed target norm in the symmetric block.
The universal hypothesis is restricted to admissible presentations. -/
def FlagInput : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Imaginary K →
    ∀ x y : K, Nonrational x y → ∀ T : Family K, Wdata x y T → SlotStable x y T →
    ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular → FlagFormula d

theorem fit_of_input (hf : FlagInput) {ρ : ℝ} (hρ : 0 < ρ) : FitValid ρ := by
  intro K fk nk gk hi x y hr T hw st n hn he P S L fp fs fl d hreg
  exact fit_of_flag d hi hw hn he (hf K hi x y hr T hw st n hn he P S L d hreg) hρ

theorem batch_of_flag (hf : FlagInput) : FitBatch :=
  select_fit (fit_of_input hf (by norm_num))

theorem trace_of_flag (hf : FlagInput) (hg : GraphValid 0.000005) : TraceGoal :=
  trace_of_valid (batch_of_flag hf) hg

theorem end_of_flag (scan : Thue366.NoncubeScan) (hf : FlagInput) (hg : GraphValid 0.000005) :
    ¬ ∃ n : ℕ, 0 < n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  end_of_trace scan (trace_of_flag hf hg)

end
end Erdos366.GraphFit


#print axioms Erdos366.GraphFit.fit_of_flag
#print axioms Erdos366.GraphFit.fit_of_input
#print axioms Erdos366.GraphFit.batch_of_flag
#print axioms Erdos366.GraphFit.trace_of_flag
#print axioms Erdos366.GraphFit.end_of_flag
