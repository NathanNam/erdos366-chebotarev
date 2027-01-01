import L62Presentation
import L62Parts
import L62Cyclic
import L62Witt

noncomputable section
namespace Global366.Jet.L62
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {p : Nat.Primes} (F : Fontaine p)

variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module F.A M] [Module F.A N] [Module F.A P]

theorem sub_and_quot {r : ℝ} (h : Refined F M r) (U : Submodule F.A M) (hu : U.FG) :
    (∃ c, Refined F U c) ∧ (∃ d, Refined F (M ⧸ U) d) :=
  parts F (fun ht hn => cyclic_parts F ht hn) (fun h => fp_refined F h) h U hu

theorem coherent_over {S : Type} [CommRing S] [Algebra F.A S]
    [Module.Finite F.A S] [Module S M] [IsScalarTower F.A S M]
    {r : ℝ} (h : Refined F M r) : Coherent S M := by
  have := fp_refined F h
  refine ⟨Module.Finite.of_restrictScalars_finite F.A S M, ?_⟩
  intro U hU
  obtain ⟨c,hc⟩ := (sub_and_quot F h (U.restrictScalars F.A) hU.restrictScalars).1
  have : Module.FinitePresentation F.A U := fp_refined F hc
  exact ascend F.A

theorem fp_modules {S : Type} [CommRing S] [Algebra F.A S] {r : ℝ}
    (h : Refined F S r) [Module S M] [IsScalarTower F.A S M] [Module.FinitePresentation S M] :
    Refined F M (length F M) := by
  have := fp_refined F h
  obtain ⟨n,K,e,hK⟩ := Module.FinitePresentation.exists_fin S M
  obtain ⟨d,hd⟩ := copies F h n
  obtain ⟨u,hu⟩ := (sub_and_quot F hd (K.restrictScalars F.A) hK.restrictScalars).2
  have hv : Refined F M u := refined_equiv F (e.symm.restrictScalars F.A) hu
  rw [(refined_sized F hv).eq_length F]
  exact hv

theorem exact_add (f : M →ₗ[F.A] N) (g : N →ₗ[F.A] P)
    (hf : Function.Injective f) (he : LinearMap.range f = LinearMap.ker g)
    (hg : Function.Surjective g) {c d : ℝ} (hc : Refined F M c) (hd : Refined F P d) :
    length F N = length F M + length F P := by
  rw [(refined_sized F hc).eq_length F, (refined_sized F hd).eq_length F]
  exact (refined_sized F (refined_exact F f g hf he hg hc hd)).eq_length F

abbrev cutIdeal (p : Nat.Primes) (t : (prism p).A) (L : ℕ) :=
  Ideal.span ({(p.val : (prism p).A)^L, t} : Set (prism p).A)
abbrev D (p : Nat.Primes) (t : (prism p).A) (L : ℕ) :=
  (prism p).A ⧸ cutIdeal p t L

theorem coherent_D (p : Nat.Primes) {t : (prism p).A} (ht : t ∈ (prism p).T)
    (hn : t ≠ 0) (L : ℕ) : Coherent (D p t L) (D p t L) := by
  have h := cut_refined p t ht hn L
  have := fp_refined (prism p) h
  exact coherent_over (prism p) h

theorem norm_D (p : Nat.Primes) {t : (prism p).A} (ht : t ∈ (prism p).T)
    (hn : t ≠ 0) (L : ℕ) :
    length (prism p) (D p t L) = (L : ℝ) * ord p ((prism p).θ t) :=
  (refined_sized (prism p) (cut_refined p t ht hn L)).eq_length (prism p)

end Global366.Jet.L62
