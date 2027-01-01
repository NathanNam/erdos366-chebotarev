import V19Frame

namespace Erdos366.FrameCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage

section
variable {A M N P : Type} [CommRing A] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module A M] [Module A N] [Module A P]
    (f : M →ₗ[A] N) (g : M →ₗ[A] P)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : LinearMap.ker f = LinearMap.ker g)

def viaKer (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : LinearMap.ker f = LinearMap.ker g) : N ≃ₗ[A] P :=
  ((f.quotKerEquivOfSurjective hf).symm.trans (Submodule.quotEquivOfEq _ _ h)).trans
    (g.quotKerEquivOfSurjective hg)

theorem viaKer_apply (y : M) : viaKer f g hf hg h (f y) = g y := by
  let e := f.quotKerEquivOfSurjective hf
  let d := g.quotKerEquivOfSurjective hg
  change d (Submodule.quotEquivOfEq _ _ h (e.symm (e (Submodule.Quotient.mk y)))) = g y
  rw [e.symm_apply_apply]
  rfl

end

variable {p : Nat.Primes} {E : Type} [Field E] {ι : Type} {m : ℕ}

/-- Reduction of columns viewed over the base Witt ring. -/
def projectA (p : Nat.Primes) (E : Type) [Field E] (x : Tilt p) (L m : ℕ) :
    let _ := Module.compHom (cols p E x L m) (algebraMap (prism p).A ((prism p).R E))
    Col ((prism p).R E) m →ₗ[(prism p).A] cols p E x L m :=
  let _ := Module.compHom (cols p E x L m) (algebraMap (prism p).A ((prism p).R E))
  { toFun := project p E x L m
    map_add' := map_add _
    map_smul' := fun a y => by
      change project p E x L m (a • y) =
        algebraMap (prism p).A ((prism p).R E) a • project p E x L m y
      rw [← IsScalarTower.algebraMap_smul ((prism p).R E) a y,map_smul] }

variable (x : Tilt p) (L : ℕ)
    (e : Col ((prism p).R E) m ≃ₗ[(prism p).A] (ι → (prism p).A))

theorem coordinate_kernel :
    let _ := Module.compHom (cols p E x L m) (algebraMap (prism p).A ((prism p).R E))
    LinearMap.ker (projectA p E x L m) =
      LinearMap.ker ((drop ((p.val:(prism p).A)^L) (bracket p x)).comp e.toLinearMap) := by
  let _ := Module.compHom (cols p E x L m) (algebraMap (prism p).A ((prism p).R E))
  ext y
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change project p E x L m y = 0 ↔ drop ((p.val:(prism p).A)^L) (bracket p x) (e y) = 0
  have hp : project p E x L m y = 0 ↔
      ∃ b c : Col ((prism p).R E) m, (p.val:(prism p).A)^L • b + bracket p x • c = y := by
    rw [project,drop_zero]
    refine exists_congr fun b => exists_congr fun c => ?_
    rw [← IsScalarTower.algebraMap_smul ((prism p).R E) ((p.val:(prism p).A)^L) b,
      ← IsScalarTower.algebraMap_smul ((prism p).R E) (bracket p x) c, map_pow, map_natCast]
  rw [hp,drop_zero]
  constructor
  · rintro ⟨b,c,rfl⟩
    exact ⟨e b,e c,by rw [map_add,map_smul,map_smul]⟩
  · rintro ⟨b,c,h⟩
    refine ⟨e.symm b,e.symm c,e.injective ?_⟩
    rw [map_add,map_smul,map_smul,e.apply_symm_apply,e.apply_symm_apply,h]

/-- The same basis at every cutoff, with no size or invertibility
condition on the cutoff or the precision. -/
def beta :
    let _ := Module.compHom (cols p E x L m) (algebraMap (prism p).A ((prism p).R E))
    cols p E x L m ≃ₗ[(prism p).A] (ι → L62.Trunc p x L) :=
  let _ := Module.compHom (cols p E x L m) (algebraMap (prism p).A ((prism p).R E))
  viaKer (projectA p E x L m) ((drop ((p.val:(prism p).A)^L) (bracket p x)).comp e.toLinearMap)
    (FiniteImage.drop_surj _ _) ((FiniteImage.drop_surj _ _).comp e.surjective) (coordinate_kernel x L e)

theorem beta_project (y : Col ((prism p).R E) m) :
    beta x L e (project p E x L m y) = drop ((p.val:(prism p).A)^L) (bracket p x) (e y) :=
  let _ := Module.compHom (cols p E x L m) (algebraMap (prism p).A ((prism p).R E))
  viaKer_apply (projectA p E x L m) ((drop ((p.val:(prism p).A)^L) (bracket p x)).comp e.toLinearMap)
    (FiniteImage.drop_surj _ _) ((FiniteImage.drop_surj _ _).comp e.surjective) (coordinate_kernel x L e) y

end
end Erdos366.FrameCost
