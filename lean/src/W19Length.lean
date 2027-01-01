import W19Change

namespace Erdos366.FrameCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage

variable {p : Nat.Primes} {S M : Type} [CommRing S] [Algebra (prism p).A S]
    [Module.Finite (prism p).A S] [AddCommGroup M] [Module S M]
    {x : Tilt p} {L : ℕ} {ι : Type} {r : ℝ}

/-- Taking the quotient after expansion in integral coordinates preserves
natural-logarithm length. Both modules have scalars restricted to the same A. -/
theorem carry_length
    (hM : RRefined (prism p) (algebraMap (prism p).A S) M r)
    (U : Submodule S M) (hu : U.FG) :
    let _ := Module.compHom M (algebraMap (prism p).A S)
    let _ : IsScalarTower (prism p).A S M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    ∀ e : M ≃ₗ[(prism p).A] (ι → Trunc p x L),
    dlength p x L ((ι → Trunc p x L) ⧸ carry e (D_surjective p (bracket p x) L) U) =
      aLength p S (M ⧸ U) := by
  intro _ _ e
  obtain ⟨_,c,_,h,_⟩ := cut_parts hM U hu
  have hc := refined_equiv (prism p) (quotient_change e (D_surjective p (bracket p x) L) U) h
  rw [series_value h]
  exact congrArg (fun t => t * Real.log p.val) ((refined_sized _ hc).eq_length _)

end
end Erdos366.FrameCost
