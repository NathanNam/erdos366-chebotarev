import P18Source

namespace Erdos366.FiniteImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer

variable {p : Nat.Primes} {S M N : Type} [CommRing S]
  [Algebra (prism p).A S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

theorem lift_series (e : M ≃ₗ[S] N) {r : ℝ}
    (h : RRefined (prism p) (algebraMap (prism p).A S) M r) :
    RRefined (prism p) (algebraMap (prism p).A S) N r := by
  let _ := Module.compHom M (algebraMap (prism p).A S)
  let _ := Module.compHom N (algebraMap (prism p).A S)
  let _ : IsScalarTower (prism p).A S M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let _ : IsScalarTower (prism p).A S N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact refined_equiv (prism p) (e.restrictScalars (prism p).A) h

theorem series_value {r : ℝ}
    (h : RRefined (prism p) (algebraMap (prism p).A S) M r) :
    aLength p S M = r * Real.log p.val := by
  exact congrArg (fun t => t * Real.log p.val)
    ((rrefined_sized (prism p) (algebraMap (prism p).A S) h).eq_length _ _)

theorem cut_parts [Module.Finite (prism p).A S] {r : ℝ}
    (h : RRefined (prism p) (algebraMap (prism p).A S) M r)
    (U : Submodule S M) (hU : U.FG) :
    ∃ c d : ℝ, RRefined (prism p) (algebraMap (prism p).A S) U c ∧
      RRefined (prism p) (algebraMap (prism p).A S) (M ⧸ U) d ∧ r = c + d := by
  let _ := Module.compHom M (algebraMap (prism p).A S)
  let _ : IsScalarTower (prism p).A S M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ :=
    sub_and_quot (prism p) h (U.restrictScalars (prism p).A) hU.restrictScalars
  refine ⟨c,d,hc,hd,?_⟩
  have hh := rrefined_exact (prism p) (algebraMap (prism p).A S)
    U.subtype U.mkQ U.subtype_injective (by simp) U.mkQ_surjective (c := c) (d := d) hc hd
  exact ((rrefined_sized _ _ h).eq_length _ _).symm.trans
    ((rrefined_sized _ _ hh).eq_length _ _)

theorem range_fg [Module.Finite S M] (f : M →ₗ[S] N) : (LinearMap.range f).FG := by
  rw [← Submodule.map_top]
  exact Module.Finite.fg_top.map f

end
end Erdos366.FiniteImage
