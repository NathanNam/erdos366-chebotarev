import BL78Bound

namespace Erdos366.JointGate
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
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice
open Erdos366.VectorGate Erdos366.FreshGate

/-- One common system at gradient zero. Every shape, all sufficiently
large scales for that shape, all aligned layouts, any finite family of residue fields. -/
theorem joint_system (K : Type) [Field K] [NumberField K] :
    ∃ P : WindowPrice.System K, (∃ Z : ScaledModel P.v₀ 0, Z.testPrice.SameTaps P.C) ∧
    ∀ S : Shape, 0 < constant (reach (levels S)) (levels S) ∧
      ∀ᶠ G : ℝ in atTop, ∀ (v : FinPlace K) (Z : ScaledModel v 0),
        Z.testPrice.SameTaps P.C → FieldLists Z.series S (offset G)
          (strip 0 ((offset G)^2/2) (by unfold offset; positivity)) := by
  obtain ⟨P,agree,w⟩ := vector_system K
  refine ⟨P,agree,fun S => ⟨(w S).1,?_⟩⟩
  filter_upwards [(w S).2] with G h
  intro v Z same
  exact field_lists (Z.tendsto_b.comp Z.tendsto_fst) (h v Z same)

end
end Erdos366.JointGate
