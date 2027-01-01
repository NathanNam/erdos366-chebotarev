import L62Along

/-!
Every short exact step over a finitely presented scalar algebra can be
read as a step in the ambient filtration, with the same factor and increment.
For quotient algebras every ambient linear map between compatible modules
comes from a unique map over the quotient.
-/

namespace Global366.Jet.L62
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

section
variable {p : Nat.Primes} (F : Fontaine p)
  {S : Type} [CommRing S] [Algebra F.A S]
  {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module S M] [Module S N] [Module S P]
  [Module F.A M] [Module F.A N] [Module F.A P]
  [IsScalarTower F.A S M] [IsScalarTower F.A S N] [IsScalarTower F.A S P]

theorem linear_over (hs : Function.Surjective (algebraMap F.A S))
    (u : M →ₗ[F.A] N) : ∃! v : M →ₗ[S] N, v.restrictScalars F.A = u := by
  let v : M →ₗ[S] N := {
    toFun := u
    map_add' := map_add u
    map_smul' := by
      intro a x
      obtain ⟨b, rfl⟩ := hs a
      change u ((algebraMap F.A S) b • x) = (algebraMap F.A S) b • u x
      rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, map_smul] }
  refine ⟨v, ?_, ?_⟩
  · ext x
    rfl
  · intro w hw
    ext x
    exact DFunLike.congr_fun hw x

variable [Module.FinitePresentation F.A S] [Module.FinitePresentation S N]
  (f : M →ₗ[S] N) (g : N →ₗ[S] P) (hf : Function.Injective f)
  (he : LinearMap.range f = LinearMap.ker g) (hg : Function.Surjective g)
  (prior : Flag F M) (hp : ∀ y : P, (p.val : S) • y = 0)

def stepD : Flag F N :=
  Flag.next F (f.restrictScalars F.A) (g.restrictScalars F.A) hf
    (by rw [LinearMap.range_restrictScalars, LinearMap.ker_restrictScalars, he])
    hg prior (fun y => by simpa only [Nat.cast_smul_eq_nsmul] using hp y)
    (Module.FinitePresentation.trans F.A N S)

theorem total_stepD :
    Flag.total F (stepD F f g hf he hg prior hp) = Flag.total F prior + length F P := by
  rfl

end

/-- The scalar assumptions for the actual quotient hold for every level. -/
theorem D_presentation (p : Nat.Primes) (t : (prism p).A) (L : ℕ) :
    Module.FinitePresentation (prism p).A (D p t L) := by
  apply Module.finitePresentation_of_surjective (cutIdeal p t L).mkQ
    (cutIdeal p t L).mkQ_surjective
  rw [Submodule.ker_mkQ]
  exact Submodule.fg_span ((Set.finite_singleton _).insert _)

theorem D_surjective (p : Nat.Primes) (t : (prism p).A) (L : ℕ) :
    Function.Surjective (algebraMap (prism p).A (D p t L)) := by
  rw [Ideal.Quotient.algebraMap_eq]
  exact Ideal.Quotient.mk_surjective

end
end Global366.Jet.L62

#print axioms Global366.Jet.L62.stepD
#print axioms Global366.Jet.L62.total_stepD
#print axioms Global366.Jet.L62.linear_over
#print axioms Global366.Jet.L62.D_presentation
#print axioms Global366.Jet.L62.D_surjective
