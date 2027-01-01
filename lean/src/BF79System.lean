import OAI.NumberTheory.Beal.Segre
import OAI.NumberTheory.Beal.Segre.Read
import OAI.NumberTheory.Beal.Cone
import OAI.NumberTheory.Beal.Bose.Existence
import OAI.NumberTheory.Beal.Gauss.Existence
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.Degree.Penalty
import OAI.NumberTheory.Beal.Degree.Segre
import OAI.NumberTheory.Beal.Sensor.Main
import OAI.NumberTheory.Beal.WindowPrice.Existence
import BF79Fragment

namespace Erdos366.FreshGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.GateExpansion
open NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice
variable {K : Type} [Field K] [NumberField K]

theorem supply (K : Type) [Field K] [NumberField K] : Nonempty (WindowPrice.System K) := by
  have := bose
  have := univBose
  have := profiles
  have := Degree.penaltyTheory
  exact WindowPrice.from_inputs Gauss.existence WindowPrice.sensorFormula K

theorem agreement (P : WindowPrice.System K) :
    ∃ Z : ScaledModel P.v₀ 0, Z.testPrice.SameTaps P.C := by
  obtain ⟨Z,h⟩ := P.C_transfer'.nonempty
  exact ⟨Z,h⟩

theorem covered (P : WindowPrice.System K) {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (hz : Z.testPrice.SameTaps P.C) :
    Segre.Saturated Z.series := by
  have := bose
  have := profiles
  have := Degree.segreTheory
  exact Segre.saturated P Z hz

end
end Erdos366.FreshGate
