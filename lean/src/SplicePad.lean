import SpliceGuide
import BasisSwitch

/-! Add dormant axes with arbitrary orders. Their cuts may be empty. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
variable {I K : Type} [Fintype I] [Field K] {σ : K →+* ℂ}
  {M N : Matrix I I K} {p r q o t : I → ℕ}

namespace Guide
variable {J : Type} [Fintype J] [DecidableEq J]
    (D : Guide M q o p σ) (b : J → ℕ)

def pad (r : I ⊕ J → ℕ) (hr : ∀ i j, r (.inl i) ≤ r (.inl j) → p i ≤ p j) :
    Guide (liftBasis J M) (Sum.elim q b) (Sum.elim o b) r σ where
  e := Equiv.sumCongr D.e (Equiv.refl _)
  C := liftBasis J D.C
  orders := by
    rintro (i|j)
    · exact D.orders i
    · rfl
  support := by
    rintro (i|i) (j|j) h
    · exact D.support i j h
    · rfl
    · rfl
    · change b j < b i at h
      simp [liftBasis,ne_of_apply_ne b h.ne.symm]
  lead := by
    intro i j hij
    rw [liftBasis,liftBasis,Matrix.fromBlocks_multiply]
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [Matrix.fromBlocks_apply₁₁,Matrix.zero_mul,add_zero,D.lead i j (hr i j hij)]
        by_cases he : i = j <;> simp [he]
      | inr j => simp
    | inr i => cases j <;> simp [Matrix.one_apply]
  built k := by
    let a : Active (Sum.elim o b) k ≃ Active o k ⊕ Active b k := Equiv.subtypeSum
    have h := (Built.split (D.built k) (Built.one (I:=Active b k)) 0).reorder a.symm a.symm
    convert h using 1
    ext i j
    rcases i with ⟨i|i,hi⟩ <;> rcases j with ⟨j|j,hj⟩ <;>
      simp [cut,liftBasis,a,Equiv.subtypeSum,Matrix.one_apply,Subtype.ext_iff,apply_ite σ]

end Guide
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Guide.pad
