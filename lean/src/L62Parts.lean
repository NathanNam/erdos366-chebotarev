import JetConcrete
import JetSplice
import Mathlib.Algebra.Module.FinitePresentation

/-!
A short exact sequence restricts to any submodule of its middle term
and descends to the corresponding quotients. When the middle submodule
is finitely generated and its image finitely presented, the submodule
on the left is finitely generated. This permits induction along a concrete
filtration without assuming that the base ring is Noetherian.
-/

namespace Global366.Jet.L62
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

section
variable {A M N P : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
    (f : M →ₗ[A] N) (g : N →ₗ[A] P)

/-- Restrict to the preimage, the given submodule and its image. -/
theorem parts_sub (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
    (U : Submodule A N) :
    ∃ i : U.comap f →ₗ[A] U, ∃ j : U →ₗ[A] U.map g,
      Function.Injective i ∧ LinearMap.range i = LinearMap.ker j ∧ Function.Surjective j := by
  let i : U.comap f →ₗ[A] U := f.restrict (fun _ hx => hx)
  let j : U →ₗ[A] U.map g := g.restrict (fun x hx => ⟨x, hx, rfl⟩)
  refine ⟨i, j, ?_, ?_, ?_⟩
  · intro x y h
    exact Subtype.ext (hf (congrArg Subtype.val h))
  · ext y
    rw [LinearMap.mem_ker]
    have he : j y = 0 ↔ y.val ∈ LinearMap.range f := by
      rw [hfg, LinearMap.mem_ker]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [he]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, rfl⟩
    · rintro ⟨x, hx⟩
      have hu : f x ∈ U := hx.symm ▸ y.property
      exact ⟨⟨x, hu⟩, Subtype.ext hx⟩
  · intro z
    obtain ⟨x, hx, h⟩ := z.property
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩

/-- The quotient sequence for the same three submodules. -/
theorem parts_quot (hfg : LinearMap.range f = LinearMap.ker g)
    (hg : Function.Surjective g) (U : Submodule A N) :
    ∃ i : (M ⧸ U.comap f) →ₗ[A] (N ⧸ U), ∃ j : (N ⧸ U) →ₗ[A] (P ⧸ U.map g),
      Function.Injective i ∧ LinearMap.range i = LinearMap.ker j ∧ Function.Surjective j := by
  refine ⟨(U.comap f).mapQ U f le_rfl, U.mapQ (U.map g) g (Submodule.le_comap_map g U),
    ?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, Submodule.mkQ_map_self]
  · rw [Submodule.range_mapQ, Submodule.ker_mapQ, Submodule.comap_map_eq,
      Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, hfg]
  · rw [← LinearMap.range_eq_top, Submodule.range_mapQ, LinearMap.range_eq_top.mpr hg,
      Submodule.map_top, Submodule.range_mkQ]

end

/-- Closure under finitely generated submodules and the corresponding
quotients, reduced to the cyclic case and finite presentation. -/
theorem parts {p : Nat.Primes} (F : Fontaine p)
    (cyc : ∀ {t : F.A}, t ∈ F.T → t ≠ 0 → ∀ U : Submodule F.A (pairMod F t),
      U.FG → (∃ c, Refined F U c) ∧ (∃ d, Refined F ((pairMod F t) ⧸ U) d))
    (fp : ∀ {N : Type} [AddCommGroup N] [Module F.A N] {c},
      Refined F N c → Module.FinitePresentation F.A N)
    {M : Type} [AddCommGroup M] [Module F.A M] {r}
    (h : Refined F M r) (U : Submodule F.A M) (hU : U.FG) :
    (∃ c, Refined F U c) ∧ (∃ d, Refined F (M ⧸ U) d) := by
  have hc := (refined_iff_concrete F).mp h
  clear h
  induction hc with
  | zero N =>
    exact ⟨⟨0, .zero U⟩, ⟨0, .zero (N ⧸ U)⟩⟩
  | step ht hn f g hf hfg hg _ ih =>
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := cyc ht hn (U.map g) (hU.map g)
    obtain ⟨i, j, hi, hij, hj⟩ := parts_sub f g hf hfg U
    have hfgU : (U.comap f).FG := by
      let _ := Module.Finite.of_fg hU
      let _ := fp hc
      apply (U.comap f).fg_top.mp
      apply Submodule.fg_of_fg_map_injective i hi
      rw [Submodule.map_top, hij]
      exact Module.FinitePresentation.fg_ker j hj
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih (U.comap f) hfgU
    obtain ⟨q, r, hq, hqr, hr⟩ := parts_quot f g hfg hg U
    exact ⟨⟨a + c, refined_exact F i j hi hij hj ha hc⟩,
      ⟨b + d, refined_exact F q r hq hqr hr hb hd⟩⟩

end
end Global366.Jet.L62

#print axioms Global366.Jet.L62.parts_sub
#print axioms Global366.Jet.L62.parts_quot
#print axioms Global366.Jet.L62.parts
