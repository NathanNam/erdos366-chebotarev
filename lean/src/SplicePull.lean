import SpliceGuide

/-! Transport a guide under simultaneous reindexing of both axes. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
variable {I K : Type} [Fintype I] [Field K] {σ : K →+* ℂ}
  {M N : Matrix I I K} {p r q o t : I → ℕ}

namespace Guide
variable {J : Type} [Fintype J] (D : Guide M q o p σ) (f : J ≃ I)

def pull : Guide (M.submatrix f f) (q ∘ f) (o ∘ f) (p ∘ f) σ where
  e := (f.trans D.e).trans f.symm
  C := D.C.submatrix f f
  orders := by
    intro i
    simp only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply,D.orders]
  support i j h := D.support _ _ h
  built k := by
    let a : Active (o ∘ f) k ≃ Active o k := f.subtypeEquiv (fun _ => Iff.rfl)
    have h := (D.built k).reorder a.symm a.symm
    convert h using 1
    ext i j
    simp [cut,a,Equiv.subtypeEquiv]
  lead i j hij := by
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_apply,D.lead _ _ hij]
    by_cases he : i=j <;> simp [he]

end Guide
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Guide.pull
