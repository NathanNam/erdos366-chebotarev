import V19Reduce

namespace Erdos366.FiniteImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer

variable {p : Nat.Primes} {M N : Type} [AddCommGroup M] [AddCommGroup N]
  [Module (prism p).A M] [Module (prism p).A N]

/-- Compute the refinement of a simultaneous two-relation quotient in
any finite basis over A. No diagonal presentation theorem is needed. -/
theorem two_relations [Module.Free (prism p).A M] [Module.Finite (prism p).A M]
    (f : M →ₗ[(prism p).A] N) (hf : Function.Surjective f)
    (x : Tilt p) (hx : x ≠ 0) (L : ℕ)
    (hk : ∀ m, f m = 0 ↔ ∃ y z : M, (p.val:(prism p).A)^L • y + bracket p x • z = m) :
    ∃ r : ℝ, Refined (prism p) N r := by
  classical
  let b := Module.Free.chooseBasis (prism p).A M
  let e := b.equivFun
  let ι := Module.Free.ChooseBasisIndex (prism p).A M
  let a := (p.val:(prism p).A)^L
  let t := bracket p x
  let g := (drop (ι:=ι) a t).comp e.toLinearMap
  have hg : Function.Surjective g := (drop_surj a t).comp e.surjective
  have he : LinearMap.ker g = LinearMap.ker f := by
    ext m
    rw [LinearMap.mem_ker,LinearMap.mem_ker,hk]
    change drop a t (e m) = 0 ↔ _
    rw [drop_zero]
    constructor
    · rintro ⟨y,z,h⟩
      exact ⟨e.symm y,e.symm z,by
        apply e.injective
        rw [map_add,map_smul,map_smul,e.apply_symm_apply,e.apply_symm_apply]
        exact h⟩
    · rintro ⟨y,z,rfl⟩
      exact ⟨e y,e z,by rw [map_add,map_smul,map_smul]⟩
  let c := ((g.quotKerEquivOfSurjective hg).symm.trans
    (Submodule.quotEquivOfEq _ _ he)).trans (f.quotKerEquivOfSurjective hf)
  exact ⟨_,refined_equiv (prism p) c (sum_refined (prism p)
    (fun _ : ι => L62.Trunc p x L) (fun _ => L * ord p ((prism p).θ t))
    (fun _ => cut_refined p t (bracket_mem p x) (bracket_ne_zero p hx) L))⟩

abbrev frameRing (p : Nat.Primes) (S : Type) [CommRing S] [Algebra (prism p).A S]
    (x : Tilt p) (L : ℕ) := S ⧸ pair ((p.val:S)^L) (cutoff p S x)

theorem frame_refined (S : Type) [CommRing S] [Algebra (prism p).A S]
    [Module.Free (prism p).A S] [Module.Finite (prism p).A S]
    (x : Tilt p) (hx : x ≠ 0) (L m : ℕ) :
    ∃ r, RRefined (prism p) (algebraMap (prism p).A S) (Col (frameRing p S x L) m) r := by
  let T := Col (frameRing p S x L) m
  let _ : Module (prism p).A T := Module.compHom T (algebraMap (prism p).A S)
  let f := drop (ι:=Fin m) ((p.val:S)^L) (cutoff p S x)
  let g : Col S m →ₗ[(prism p).A] T := {
    toFun := f
    map_add' := map_add f
    map_smul' := fun a y => by
      change f (a • y) = algebraMap (prism p).A S a • f y
      rw [← IsScalarTower.algebraMap_smul S a y,map_smul]
  }
  apply two_relations g (drop_surj _ _) x hx L
  intro y
  change f y = 0 ↔ _
  rw [drop_zero]
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  rw [← IsScalarTower.algebraMap_smul S ((p.val:(prism p).A)^L) a,
    ← IsScalarTower.algebraMap_smul S (bracket p x) b, map_pow, map_natCast]

end
end Erdos366.FiniteImage
