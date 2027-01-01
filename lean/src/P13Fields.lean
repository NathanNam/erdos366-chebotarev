import A13End
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace Erdos366.Prices.Laws
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The compositum of finitely many embedded number fields is a number
field. The same construction handles an empty family and repeated fields
with different embeddings. -/
theorem common_field {A : Type} [Field A] [CharZero A]
    {I : Type*} [Finite I] (K : I → Type) [∀ r, Field (K r)] [∀ r, NumberField (K r)]
    (i : ∀ r, K r →+* A) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (j : F →+* A)
      (e : ∀ r, K r →+* F), ∀ r, j.comp (e r) = i r := by
  let E (r : I) := (i r).toRatAlgHom.fieldRange
  have hfd : ∀ r, FiniteDimensional ℚ (E r) := fun r =>
    (i r).toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  let F := ⨆ r, E r
  have hF : FiniteDimensional ℚ F :=
    IntermediateField.finiteDimensional_iSup_of_finite (t := E)
  have h (r : I) (x : K r) : i r x ∈ F :=
    (le_iSup E r : E r ≤ F) (show i r x ∈ E r from ⟨x,rfl⟩)
  exact ⟨F, inferInstance, .mk, F.val.toRingHom,
    fun r => (i r).codRestrict F.toSubfield (h r), fun _ => rfl⟩

end Erdos366.Prices.Laws
