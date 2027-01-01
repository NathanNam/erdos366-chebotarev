import V19Source

namespace Erdos366.FrameCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage

variable {A S T M N : Type} [CommRing A] [CommRing S] [CommRing T]
    [Algebra A S] [Algebra A T]
    [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M]
    [AddCommGroup N] [Module T N] [Module A N] [IsScalarTower A T N]
    (e : M ≃ₗ[A] N) (ht : Function.Surjective (algebraMap A T))

/-- The columns in the new basis form a submodule over the quotient
coefficient ring: its scalars all have lifts to A. -/
def carry (ht : Function.Surjective (algebraMap A T)) (U : Submodule S M) : Submodule T N where
  carrier := {y | e.symm y ∈ U}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact show e.symm (a + b) ∈ U from (map_add e.symm a b).symm ▸ U.add_mem ha hb
  smul_mem' := by
    intro t y hy
    obtain ⟨a,rfl⟩ := ht t
    change e.symm (algebraMap A T a • y) ∈ U
    rw [IsScalarTower.algebraMap_smul,map_smul,← IsScalarTower.algebraMap_smul S]
    exact U.smul_mem _ hy

theorem carry_eq (U : Submodule S M) :
    (U.restrictScalars A).map e.toLinearMap = (carry e ht U).restrictScalars A := by
  ext y
  change (∃ m, m ∈ U ∧ e m = y) ↔ e.symm y ∈ U
  constructor
  · rintro ⟨m,hm,rfl⟩
    rwa [e.symm_apply_apply]
  · exact fun h => ⟨e.symm y,h,e.apply_symm_apply y⟩

theorem carry_fg [Module.Finite A S] {U : Submodule S M} (hu : U.FG) :
    (carry e ht U).FG := by
  apply Submodule.FG.of_restrictScalars A
  rw [← carry_eq]
  exact hu.restrictScalars.map e.toLinearMap

theorem carry_inf (U W : Submodule S M) :
    carry e ht (U ⊓ W) = carry e ht U ⊓ carry e ht W := by
  ext y
  rfl

def quotient_change (U : Submodule S M) :
    (M ⧸ U) ≃ₗ[A] (N ⧸ carry e ht U) :=
  Submodule.Quotient.equiv (U.restrictScalars A)
    ((carry e ht U).restrictScalars A) e (carry_eq e ht U)

end
end Erdos366.FrameCost
