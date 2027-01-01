import ThueWindow
import UnfoldSourceFrame

/-! Statement inventory only. A declaration of type Prop defines a question.
It gives no inhabitant of the proposition. No proof or additional axiom. -/
namespace Erdos366.DMap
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

def Window (a : ℕ) : Prop :=
  Near a ∧ Thue366.filters a ∧ 7*2^192 < 6*weight a ∧
    weight a^10 * (Mixed366.rest a * Mixed366.tax a (a-1)) < 5*2^9111

def TraceGoal : Prop :=
  ∀ a, Window a → traceValue a (a-1) ≤ 0.023846

def GapGoal : Prop :=
  ∀ a, Window a → AnyGap a (a-1) 0.023846

/-- Directly plugs into gap_of_certificate. -/
def OneD : Prop :=
  ∀ a, Window a → Certificate a (a-1) 0.000001 0.000010

/-- Allow the split to depend on the actual input. -/
def SplitD : Prop :=
  ∀ a, Window a → ∃ ε τ : ℝ, ε + τ ≤ 0.000011 ∧ Certificate a (a-1) ε τ

/-- A sharper single comparison retaining signed costs, the degree factor
and the number of stable marks. The upper estimates w may be exact. -/
def NetD : Prop :=
  ∀ a, Window a →
  ∃ R, RootList a (a-1) R ∧ ∃ M : ℕ, M.Prime ∧
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
      (f : E →ₐ[ℚ] ℂ) (z : E) (u : Idx → E), Lifts (orient a (a-1)) M R f z u ∧
  ∃ (V : Idx → Family E), Best (support a (a-1)) z u V ∧
  ∃ (n : ℕ) (w v : Idx → ℝ), 0 < n ∧ Even n ∧
    (∀ i, Recorded (lhsMark u i) (rhsMark z u i) (V i) n (w i) (v i)) ∧
    meanDeficit z u V v + meanDeficit z u V w +
      (active z u V).card / (24:ℝ) * (6*n/(n+2:ℝ) * Fixed.WQ) ≤ 0.023846

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

/-- Particular stable record, one weight. The normalized slack ρ can be negative. -/
def OneFrame (d : Presentation x y P S L n)
    (Y : System F (Module.finrank ℚ F) n) (W : Family F) (ρ : ℝ) : Prop :=
  ApproxLength d Y W ρ

#check Thue366.sufficient
#check feasible
#check mean_balance
#check gap_of_certificate
#check any_of_gap
#check value_of_any
#check value_of_length
#check length_of_positive
#check deficit_le
#check exact_balance
#check weighted_of_operator
#check Presentation.positive_bound
#check Presentation.positive_fee
#check peak_iff_value
#check Realizes.stable
#check OneD
#check NetD
end
end Erdos366.DMap
