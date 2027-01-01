import JetRestrict
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} (F : Fontaine p)
variable {S : Type} [CommRing S] (up : F.A →+* S)
    {M N P : Type} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module S P]

theorem rsize_exact (f : M →ₗ[S] N) (g : N →ₗ[S] P)
    (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
    (hg : Function.Surjective g) {c d : ℝ} (hM : RSize F up M c) (hP : RSize F up P d) :
    RSize F up N (c + d) := by
  let _ : Module F.A M := Module.compHom M up
  let _ : Module F.A N := Module.compHom N up
  let _ : Module F.A P := Module.compHom P up
  let f' : M →ₗ[F.A] N :=
    { toFun := f, map_add' := map_add f, map_smul' := fun a x => map_smul f (up a) x }
  let g' : N →ₗ[F.A] P :=
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => map_smul g (up a) x }
  refine sized_exact F f' g' hf ?_ hg hM hP
  ext x
  change x ∈ LinearMap.range f ↔ x ∈ LinearMap.ker g
  rw [hfg]

#print axioms rsize_exact
end
end Global366.Jet
