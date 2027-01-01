import L62Coherence
import L62Power
import L62Positive
import Mathlib.Algebra.Module.Torsion.Basic

noncomputable section
namespace Global366.Jet.L62
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {p : Nat.Primes} (F : Fontaine p)


variable {M : Type} [AddCommGroup M] [Module F.A M]

theorem piece_refined {t : F.A} (ht : t ∈ F.T) (hn : t ≠ 0)
    (hp : ∀ y : M, (p.val : F.A) • y = 0) (hz : ∀ y : M, t • y = 0)
    (hfp : Module.FinitePresentation F.A M) : Refined F M (length F M) := by
  have htor : Module.IsTorsionBySet F.A M (pairIdeal F t) := by
    intro x a
    obtain ⟨u,v,e⟩ := Ideal.mem_span_pair.mp a.property
    rw [← e, add_smul, mul_smul, mul_smul, hp, hz, smul_zero, smul_zero, zero_add]
  let _ := htor.module
  have : Module.FinitePresentation (pairMod F t) M := ascend F.A
  exact fp_modules F (refined_pair F ht hn)

/-- A filtration encoded by its successive short exact sequences. -/
inductive Flag : (N : Type) → [AddCommGroup N] → [Module F.A N] → Type 1 where
  | zero (N : Type) [AddCommGroup N] [Module F.A N] [Subsingleton N] : Flag N
  | step {U N P : Type} [AddCommGroup U] [Module F.A U] [AddCommGroup N] [Module F.A N]
      [AddCommGroup P] [Module F.A P] (f : U →ₗ[F.A] N) (g : N →ₗ[F.A] P)
      (hf : Function.Injective f) (he : LinearMap.range f = LinearMap.ker g)
      (hg : Function.Surjective g) (prior : Flag U)
      (hp : ∀ z : P, (p.val : F.A) • z = 0) (hfp : Module.FinitePresentation F.A P) : Flag N

def Flag.total {M : Type} [AddCommGroup M] [Module F.A M] : Flag F M → ℝ
  | @Flag.zero _ _ _ _ _ _ => 0
  | @Flag.step _ _ _ _ P _ _ _ _ _ _ _ _ _ _ _ prior _ _ =>
      Flag.total prior + length F P

def Flag.Each {M : Type} [AddCommGroup M] [Module F.A M] (pred : ∀ (N : Type) [AddCommGroup N] [Module F.A N], Prop) :
    Flag F M → Prop
  | @Flag.zero _ _ _ _ _ _ => True
  | @Flag.step _ _ _ _ P _ _ _ _ _ _ _ _ _ _ _ prior _ _ =>
      Flag.Each pred prior ∧ pred P

theorem flag_exists (h : PowerSeries F M) : Nonempty (Flag F M) := by
  induction h with
  | zero N => exact ⟨.zero N⟩
  | step f g hf he hg _ hp hfp ih =>
    exact ⟨.step f g hf he hg ih.some hp hfp⟩

end Global366.Jet.L62
