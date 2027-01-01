module
public import OAI.NumberTheory.Beal.Jets.Over
import all OAI.NumberTheory.Beal.Jets.Over

namespace Erdos366.Action
open OAI.NumberTheory.Beal.Jets NumberField
open scoped TensorProduct
set_option autoImplicit false

variable (E : Type) [Field E] (R : Type) [CommRing R]

public noncomputable def wrap : (R ⊗[ℤ] 𝓞 E) ≃+* Over E R := RingEquiv.refl _

public theorem wrap_left (x : R) :
    wrap E R (algebraMap R (R ⊗[ℤ] 𝓞 E) x) = Over.l x := by
  exact Eq.refl _

public theorem wrap_right (y : 𝓞 E) :
    wrap E R (Algebra.TensorProduct.includeRight (R := ℤ) y) = Over.r y := by
  exact Eq.refl _

end Erdos366.Action
