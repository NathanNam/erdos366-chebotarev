import L62Coherence

/-! Build the filtration by powers of p. The successive quotients remain
finitely presented over A because pM is finitely generated at each step. -/

namespace Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false

variable {p : Nat.Primes} (F : Fontaine p)

/-- A finite filtration with finitely presented factors killed by p. -/
inductive PowerSeries : (M : Type) → [AddCommGroup M] → [Module F.A M] → Prop where
  | zero (M : Type) [AddCommGroup M] [Module F.A M] [Subsingleton M] :
      PowerSeries M
  | step {M N P : Type} [AddCommGroup M] [Module F.A M]
      [AddCommGroup N] [Module F.A N] [AddCommGroup P] [Module F.A P]
      (f : M →ₗ[F.A] N) (g : N →ₗ[F.A] P)
      (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
      (hg : Function.Surjective g) (h : PowerSeries M)
      (hp : ∀ z : P, (p.val : F.A) • z = 0)
      (hfp : Module.FinitePresentation F.A P) : PowerSeries N

/-- At each step take pM as the lower term and M/pM as the factor. -/
theorem power_series {M : Type} [AddCommGroup M] [Module F.A M]
    {r : ℝ} (h : Refined F M r) (L : ℕ) (hp : ∀ v : M, (p.val : F.A)^L • v = 0) :
    PowerSeries F M := by
  induction L generalizing M r with
  | zero =>
    have hz (v : M) : v = 0 := by simpa only [pow_zero,one_smul] using hp v
    let _ : Subsingleton M := ⟨fun x y => (hz x).trans (hz y).symm⟩
    exact .zero M
  | succ L ih =>
    let μ := (p.val : F.A) • (LinearMap.id : M →ₗ[F.A] M)
    let U := LinearMap.range μ
    have hU : U.FG := by
      let _ := fp_refined F h
      rw [show U = Submodule.map μ ⊤ from (Submodule.map_top μ).symm]
      exact Module.Finite.fg_top.map μ
    obtain ⟨⟨_,hu⟩,⟨_,hq⟩⟩ := sub_and_quot F h U hU
    refine .step U.subtype U.mkQ U.subtype_injective (by simp)
      U.mkQ_surjective (ih hu ?_) ?_ (fp_refined F hq)
    · intro x
      apply Subtype.ext
      change (p.val : F.A)^L • x.val = 0
      obtain ⟨v,hv⟩ := x.property
      rw [← hv]
      change (p.val : F.A)^L • (p.val : F.A) • v = 0
      rw [← mul_smul,← pow_succ,hp]
    · intro z
      obtain ⟨v,rfl⟩ := U.mkQ_surjective z
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero U).mpr (LinearMap.mem_range_self μ v)

end
end Global366.Jet.L62

#check Global366.Jet.L62.PowerSeries.step
#check Global366.Jet.L62.power_series
#print axioms Global366.Jet.L62.power_series
