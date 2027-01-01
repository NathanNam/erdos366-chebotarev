import W19Change

namespace Erdos366.FrameCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage

variable {p : Nat.Primes} {S M N : Type} [CommRing S]
  [Algebra (prism p).A S] [Module.Finite (prism p).A S]
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N] {r t : ℝ}

theorem kernel_fg (f : M →ₗ[S] N)
    (hM : RRefined (prism p) (algebraMap (prism p).A S) M r)
    (hN : RRefined (prism p) (algebraMap (prism p).A S) N t) :
    (LinearMap.ker f).FG := by
  let _ := Module.compHom M (algebraMap (prism p).A S)
  let _ := Module.compHom N (algebraMap (prism p).A S)
  let _ : IsScalarTower (prism p).A S M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let _ : IsScalarTower (prism p).A S N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let _ : Module.Finite S M := (coherent_over (prism p) (S:=S) (M:=M) hM).1
  let _ : Module.FinitePresentation S (LinearMap.range f) :=
    (coherent_over (prism p) (S:=S) (M:=N) hN).2 _ (FiniteImage.range_fg f)
  rw [← LinearMap.ker_rangeRestrict]
  exact Module.FinitePresentation.fg_ker f.rangeRestrict
    (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict f))

theorem intersection_fg (f : M →ₗ[S] N)
    (hM : RRefined (prism p) (algebraMap (prism p).A S) M r)
    (hN : RRefined (prism p) (algebraMap (prism p).A S) N t)
    (U : Submodule S M) (hu : U.FG) :
    (U ⊓ LinearMap.ker f).FG := by
  obtain ⟨_,_,h,_,_⟩ := cut_parts hM U hu
  have hfg := (kernel_fg (f.comp U.subtype) h hN).map U.subtype
  rw [LinearMap.ker_comp,Submodule.map_comap_eq,Submodule.range_subtype] at hfg
  exact hfg

end
end Erdos366.FrameCost
