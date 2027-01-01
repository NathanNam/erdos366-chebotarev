import BO78Residue

namespace Erdos366.RingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
open Polynomial IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {b : ℕ} {π : R}

theorem root_maximal (h : 0 < b) (hp : Irreducible π) :
    (Ideal.span {root b π}).IsMaximal := by
  rw [← root_ideal h hp]
  exact RingHom.ker_isMaximal_of_surjective _ (onto_red h hp)

theorem unique_maximal (h : 0 < b) (hp : Irreducible π)
    (I : Ideal (Extension b π)) (hi : I.IsMaximal) :
    I = Ideal.span {root b π} := by
  let _ : Algebra.IsIntegral R (Extension b π) :=
    AdjoinRoot.isIntegral_of_monic (monic_eqn h π)
  have eq := eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) I)
  have a : π ∈ I.under R := by
    rw [eq,hp.maximalIdeal_eq,Ideal.mem_span_singleton]
  have co : base b π π ∈ I := a
  have t : root b π ∈ I := hi.isPrime.mem_of_pow_mem b (by rwa [root_power])
  exact ((root_maximal h hp).eq_of_le hi.ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr t))).symm

/-- A separate conclusion about the local ring, beyond the input
properties required by the price proof. -/
theorem extension_dvr (h : 0 < b) (hp : Irreducible π) :
    letI : IsDomain (Extension b π) := domain h hp
    IsDiscreteValuationRing (Extension b π) := by
  let _ : IsDomain (Extension b π) := domain h hp
  let _ : IsLocalRing (Extension b π) :=
    IsLocalRing.of_unique_max_ideal ⟨_,root_maximal h hp,unique_maximal h hp⟩
  let _ : Module.Finite R (Extension b π) := (monic_eqn h π).finite_adjoinRoot
  let _ : IsNoetherianRing (Extension b π) := IsNoetherianRing.of_finite R _
  have eq := eq_maximalIdeal (root_maximal h hp)
  have nf : ¬ IsField (Extension b π) := by
    rw [isField_iff_maximalIdeal_eq,← eq,Ideal.span_singleton_eq_bot]
    exact root_ne h hp
  have m : (maximalIdeal (Extension b π)).IsPrincipal := ⟨⟨_,eq.symm⟩⟩
  exact ((IsDiscreteValuationRing.TFAE _ nf).out 1 5).mpr m

theorem uniformizer (h : 0 < b) (hp : Irreducible π) :
    Irreducible (root b π) := by
  let _ : IsDomain (Extension b π) := domain h hp
  let _ : IsDiscreteValuationRing (Extension b π) := extension_dvr h hp
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    (eq_maximalIdeal (root_maximal h hp)).symm

end
end Erdos366.RingGate
