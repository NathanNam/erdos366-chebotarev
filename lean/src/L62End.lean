import L62Module

noncomputable section
namespace Global366.Jet.L62
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable (p : Nat.Primes) (z : Tilt p) (L : ℕ)

def Additive : Prop :=
  ∀ (M N P : Type) [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module (Trunc p z L) M] [Module (Trunc p z L) N] [Module (Trunc p z L) P]
    [Module.FinitePresentation (Trunc p z L) M] [Module.FinitePresentation (Trunc p z L) N]
    [Module.FinitePresentation (Trunc p z L) P]
    (f : M →ₗ[Trunc p z L] N) (g : N →ₗ[Trunc p z L] P),
    Function.Injective f → LinearMap.range f = LinearMap.ker g → Function.Surjective g →
    dlength p z L N = dlength p z L M + dlength p z L P

theorem additivity (hz : z ≠ 0) : Additive p z L := by
  intro M N P _ _ _ _ _ _ _ _ _ f g hf he hg
  let φ := algebraMap (prism p).A (Trunc p z L)
  let _ := Module.compHom M φ
  let _ := Module.compHom N φ
  let _ := Module.compHom P φ
  have h : Refined (prism p) N (length (prism p) M + length (prism p) P) :=
    rrefined_exact (prism p) φ f g hf he hg (drefined p z L hz M) (drefined p z L hz P)
  change length (prism p) N * Real.log p.val =
    length (prism p) M * Real.log p.val + length (prism p) P * Real.log p.val
  rw [(refined_sized _ h).eq_length (prism p), add_mul]

theorem normalized (hz : z ≠ 0) :
    dlength p z L (Trunc p z L) = (L : ℝ) * nu p z := by
  change length (prism p) (Trunc p z L) * Real.log p.val = _
  rw [nu_eq, val0_bracket, norm_D p (bracket_mem p z) (bracket_ne_zero p hz), mul_assoc]

/-- Spectral.tex, 6239–6251. The parameter x is the value of a nonzero
element z of the tilt. The cutoff T_x is its Teichmüller lift. -/
def TruncatedWittLength : Prop :=
  Coherent (Trunc p z L) (Trunc p z L) ∧
  (∀ (M : Type) [AddCommGroup M] [Module (Trunc p z L) M]
    [Module.FinitePresentation (Trunc p z L) M], ModuleClaim p z L M) ∧
  Additive p z L ∧ dlength p z L (Trunc p z L) = (L : ℝ) * nu p z

theorem truncated_witt_length (hz : z ≠ 0) : TruncatedWittLength p z L :=
  ⟨coherent_D p (bracket_mem p z) (bracket_ne_zero p hz) L,
   fun M => module_claim p z L hz M, additivity p z L hz, normalized p z L hz⟩

/-- The source range, with the positive energy displayed as a separate variable. -/
theorem lemma_6_2 (x : ℝ) (_hx : 0 < x) (_hL : 1 ≤ L) (hz : z ≠ 0)
    (hval : nu p z = x) :
    Coherent (Trunc p z L) (Trunc p z L) ∧
    (∀ (M : Type) [AddCommGroup M] [Module (Trunc p z L) M]
      [Module.FinitePresentation (Trunc p z L) M], ModuleClaim p z L M) ∧
    Additive p z L ∧ dlength p z L (Trunc p z L) = (L : ℝ) * x := by
  subst x
  exact truncated_witt_length p z L hz

#print axioms truncated_witt_length
#print axioms lemma_6_2
end Global366.Jet.L62
