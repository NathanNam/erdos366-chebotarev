import P13Projection
import P13Closed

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

/-- A field law gives one family of prime laws that works on every
subfield at once, including different embeddings through the same field. -/
theorem fits_below [Algebra.IsAlgebraic ℚ A] (h : AllTests H j) :
    ∃ ν : PrimeLaws H, ∀ {K : Type} [Field K] [NumberField K] (e : K →+* F),
      Fits ν (j.comp e) := by
  let : MeasurableSpace (Family H j 1) := borel _
  let : BorelSpace (Family H j 1) := ⟨rfl⟩
  obtain ⟨μ,hμ⟩ := h
  obtain ⟨ν,hν⟩ := projects_exists μ
  refine ⟨ν,fun {_} _ _ e => ⟨projected_mass hν e,?_⟩⟩
  intro T t ht s
  obtain ⟨hs,hb⟩ := hμ (liftTest e T) t ht
  rw [lift_arch] at hb
  have hn (w : FinPlace F) : 0 ≤ expense μ (liftTest e T) ht w :=
    integral_nonneg (fun P => part_nn (scaled P ht) _ w)
  simp only [projected_cost hν]
  exact (pplace_sum_le hn hs s).trans hb

/-- A number field with a specified embedding into the fixed extension. -/
structure Input (A : Type) [Field A] where
  source : Type
  field : Field source
  number : NumberField source
  embedding : source →+* A

attribute [instance] Input.field Input.number

end
end Erdos366.Prices.Laws
