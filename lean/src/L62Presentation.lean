import JetConcrete
import JetSplice
import Mathlib.Algebra.Module.FinitePresentation

noncomputable section
namespace Global366.Jet.L62
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {p : Nat.Primes} (F : Fontaine p)

theorem fp_refined {N : Type} [AddCommGroup N] [Module F.A N] {c : ℝ}
    (h : Refined F N c) : Module.FinitePresentation F.A N := by
  replace h := (refined_iff_concrete F).mp h
  induction h with
  | zero => infer_instance
  | @step M N _ _ _ _ c t ht hn f g hf hfg hg _ ih =>
    have hp : Module.FinitePresentation F.A (pairMod F t) := by
      apply Module.finitePresentation_of_surjective (pairIdeal F t).mkQ
        (pairIdeal F t).mkQ_surjective
      rw [Submodule.ker_mkQ]
      exact Submodule.fg_span ((Set.finite_singleton _).insert _)
    have e := (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hfg)
    have hk : Module.FinitePresentation F.A (LinearMap.ker g) :=
      Module.FinitePresentation.of_equiv e
    exact Module.finitePresentation_of_ker g hg

theorem copies {N : Type} [AddCommGroup N] [Module F.A N] {r : ℝ}
    (h : Refined F N r) (n : ℕ) : ∃ c, Refined F (Fin n → N) c := by
  induction n with
  | zero => exact ⟨0, .zero _⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨r+d, refined_equiv F (Fin.consLinearEquiv F.A (n:=n) (fun _ => N)) ?_⟩
    exact refined_exact F (LinearMap.inl F.A N (Fin n → N)) (LinearMap.snd F.A N (Fin n → N))
      (fun _ _ e => congrArg Prod.fst e) (LinearMap.range_inl ..)
      (fun x => ⟨(0,x),rfl⟩) h hd

def Coherent (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  Module.Finite R M ∧ ∀ U : Submodule R M, U.FG → Module.FinitePresentation R U

theorem ascend (R : Type) {S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    [Module.FinitePresentation R M] [Module.Finite R S] : Module.FinitePresentation S M := by
  have : Module.Finite S M := Module.Finite.of_restrictScalars_finite R S M
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' S M
  apply Module.finitePresentation_of_surjective f hf
  apply Submodule.FG.of_restrictScalars R
  rw [← LinearMap.ker_restrictScalars]
  exact Module.FinitePresentation.fg_ker (f.restrictScalars R) hf

end Global366.Jet.L62
