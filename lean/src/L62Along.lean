import L62Flags

noncomputable section
namespace Global366.Jet.L62
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {p : Nat.Primes} (F : Fontaine p)

variable {M : Type} [AddCommGroup M] [Module F.A M]

theorem Flag.compare {t : F.A} (ht : t ∈ F.T) (hn : t ≠ 0)
    (σ : Flag F M) (kill : ∀ x : M, t • x = 0) :
    Refined F M (Flag.total F σ) ∧
    Flag.Each F (fun P _ _ => Positive F (ord p (F.θ t)) P (length F P)) σ := by
  induction σ with
  | zero N => exact ⟨.zero _, trivial⟩
  | @step U N P _ _ _ _ _ _ f g hf he hg prior hp hfp ih =>
    have hu (u : U) : t • u = 0 := hf (by rw [map_smul,kill,map_zero])
    have hq (v : P) : t • v = 0 := by
      obtain ⟨y,rfl⟩ := hg v
      rw [← map_smul,kill,map_zero]
    obtain ⟨hprev,hall⟩ := ih hu
    have r := piece_refined F ht hn hp hq hfp
    exact ⟨refined_exact F f g hf he hg hprev r, hall, positive_of_refined F r ht hn hq⟩

theorem Flag.independent {t : F.A} (ht : t ∈ F.T) (hn : t ≠ 0)
    (kill : ∀ x : M, t • x = 0) (σ τ : Flag F M) :
    Flag.total F σ = Flag.total F τ :=
  refined_unique F (Flag.compare F ht hn σ kill).1 (Flag.compare F ht hn τ kill).1

theorem Flag.fp (σ : Flag F M) : Module.FinitePresentation F.A M := by
  induction σ with
  | zero => infer_instance
  | step f g hf he hg _ _ _ ih =>
    have e := (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ he)
    have hk := Module.FinitePresentation.of_equiv e
    exact Module.finitePresentation_of_ker g hg

/-- Finite presentations of the two terms suffice for the quotient. -/
def Flag.next {N P : Type} [AddCommGroup N] [Module F.A N] [AddCommGroup P] [Module F.A P]
    (f : M →ₗ[F.A] N) (g : N →ₗ[F.A] P) (hf : Function.Injective f)
    (he : LinearMap.range f = LinearMap.ker g) (hg : Function.Surjective g)
    (σ : Flag F M) (hp : ∀ z : P, (p.val : F.A) • z = 0)
    (hfp : Module.FinitePresentation F.A N) : Flag F N := by
  have := Flag.fp F σ
  refine Flag.step f g hf he hg σ hp (Module.finitePresentation_of_surjective g hg ?_)
  rw [← he]
  exact Submodule.fg_range f

end Global366.Jet.L62
