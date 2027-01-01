import P13Fields
import P13Height

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A K I X Y : Type} [Field K] [NumberField K] [Field A]
variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {s : Finset (FinPlace K)}
variable [CharZero A] {F : Type} [Field F] [NumberField F] {j : F →+* A}
variable {v : FinPlace ℚ}

/-- The archimedean height descends to entries in the fixed extension,
independently of which embedded field is used to present them. -/
theorem arch_invariant (i : K →+* A) (j : F →+* A) (a : X → K) (b : X → F)
    (h : i ∘ a = j ∘ b) : Price.arch a = Price.arch b := by
  let B := i.toRatAlgHom.fieldRange
  let C := j.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ B := i.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ C := j.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  let D := B ⊔ C
  have : FiniteDimensional ℚ D := IntermediateField.finiteDimensional_sup B C
  let : NumberField D := .mk
  let f : K →+* D := i.codRestrict D.toSubfield
    (fun x => (le_sup_left : B ≤ D) (show i x ∈ B from ⟨x,rfl⟩))
  let g : F →+* D := j.codRestrict D.toSubfield
    (fun y => (le_sup_right : C ≤ D) (show j y ∈ C from ⟨y,rfl⟩))
  have eq : f ∘ a = g ∘ b := funext fun x => Subtype.ext (congrFun h x)
  rw [← Price.arch_map f a,eq,Price.arch_map g b]

end
end Erdos366.Prices.Laws
