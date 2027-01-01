import JetConcrete
import JetSplice
import L62Coherence

/-!
An additive content on finitely presented modules killed by p and t
is forced by its values on the cyclic factors.  The induction uses the
concrete filtration and does not assume invariance of content under
changes of presentation.
-/
namespace Global366.Jet.L62
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {p : Nat.Primes} (F : Fontaine p)

def ContentDomain (t : F.A) (M : Type) [AddCommGroup M] [Module F.A M] : Prop :=
  Module.FinitePresentation F.A M ∧ (∀ x : M, (p.val : F.A) • x = 0) ∧ (∀ x : M, t • x = 0)

structure ContentLaws (t : F.A) (v : ∀ (M : Type) [AddCommGroup M] [Module F.A M], ℝ) : Prop where
  zero : ∀ (M : Type) [AddCommGroup M] [Module F.A M] [Subsingleton M],
    ContentDomain F t M → v M = 0
  add : ∀ {M N P : Type} [AddCommGroup M] [Module F.A M] [AddCommGroup N] [Module F.A N]
    [AddCommGroup P] [Module F.A P] (f : M →ₗ[F.A] N) (g : N →ₗ[F.A] P),
    Function.Injective f → LinearMap.range f = LinearMap.ker g → Function.Surjective g →
    ContentDomain F t M → ContentDomain F t N → ContentDomain F t P → v N = v M + v P
  pair : ∀ {b : F.A}, b ∈ F.T → b ≠ 0 → ord p (F.θ b) ≤ ord p (F.θ t) →
    v (pairMod F b) = ord p (F.θ b)

theorem content_unique {t : F.A} (ht : t ∈ F.T) (hn : t ≠ 0)
    (v : ∀ (M : Type) [AddCommGroup M] [Module F.A M], ℝ) (hv : ContentLaws F t v)
    {M : Type} [AddCommGroup M] [Module F.A M] {r : ℝ} (h : Refined F M r)
    (hp : ∀ x : M, (p.val : F.A) • x = 0) (htM : ∀ x : M, t • x = 0) :
    v M = length F M := by
  rw [(refined_sized F h).eq_length F]
  replace h := (refined_iff_concrete F).mp h
  induction h with
  | zero N => exact hv.zero N ⟨by infer_instance, hp, htM⟩
  | @step A B _ _ _ _ c b hb hb0 f g hf hfg hg h ih =>
    have hpA (x : A) : (p.val : F.A) • x = 0 := by
      apply hf
      rw [map_smul, hp, map_zero]
    have htA (x : A) : t • x = 0 := by
      apply hf
      rw [map_smul, htM, map_zero]
    have htP (y : pairMod F b) : t • y = 0 := by
      obtain ⟨x, rfl⟩ := hg y
      rw [← map_smul, htM, map_zero]
    have hle := (pair_criterion F hb hb0 ht hn).mp (htP _)
    have ha := (refined_iff_concrete F).mpr h
    have hpref := refined_pair F hb hb0
    have hmid := refined_exact F f g hf hfg hg ha hpref
    rw [hv.add f g hf hfg hg ⟨fp_refined F ha, hpA, htA⟩
      ⟨fp_refined F hmid, hp, htM⟩ ⟨fp_refined F hpref, pair_pkilled F, htP⟩,
      ih hpA htA, hv.pair hb hb0 hle]

end
end Global366.Jet.L62

#print axioms Global366.Jet.L62.content_unique
