import JetConcrete

/-! Delete the zero factors of a concrete filtration. A bracket annihilating
the whole module bounds the order of every retained factor. -/

namespace Global366.Jet.L62
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} (F : Fontaine p)

/-- A filtration by cyclic factors A/(p,t) with orders in (0,x]. -/
inductive Positive (x : ℝ) : (M : Type) → [AddCommGroup M] → [Module F.A M] → ℝ → Prop where
  | zero (M : Type) [AddCommGroup M] [Module F.A M] [Subsingleton M] :
      Positive x M 0
  | step {M N : Type} [AddCommGroup M] [Module F.A M] [AddCommGroup N] [Module F.A N]
      {c : ℝ} {t : F.A} (ht : t ∈ F.T) (hn : t ≠ 0)
      (hpos : 0 < ord p (F.θ t)) (hle : ord p (F.θ t) ≤ x)
      (f : M →ₗ[F.A] N) (g : N →ₗ[F.A] pairMod F t)
      (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
      (hg : Function.Surjective g) (h : Positive x M c) :
      Positive x N (c + ord p (F.θ t))

variable {M N : Type} [AddCommGroup M] [Module F.A M] [AddCommGroup N] [Module F.A N]
    {x r : ℝ}

theorem positive_equiv (e : M ≃ₗ[F.A] N) (h : Positive F x M r) :
    Positive F x N r := by
  cases h with
  | zero =>
    let _ : Subsingleton N := ⟨fun a b => e.symm.injective (Subsingleton.elim _ _)⟩
    exact .zero N
  | step ht hn hpos hle f g hf hfg hg hM =>
    refine .step ht hn hpos hle (e.toLinearMap.comp f) (g.comp e.symm.toLinearMap)
      (e.injective.comp hf) ?_ (hg.comp e.symm.surjective) hM
    ext y
    rw [LinearMap.mem_ker, LinearMap.comp_apply,LinearEquiv.coe_coe,← LinearMap.mem_ker,← hfg]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z,(e.symm_apply_apply _).symm⟩
    · rintro ⟨z,hz⟩
      exact ⟨z,e.eq_symm_apply.mp hz⟩

theorem positive_refined (h : Positive F x M r) : Refined F M r := by
  induction h with
  | zero B => exact .zero B
  | step ht hn _ _ f g hf hfg hg _ ih =>
    exact refined_pair_step F ht hn f g hf hfg hg ih

theorem positive_of_refined (h : Refined F M r)
    {t : F.A} (ht : t ∈ F.T) (hn : t ≠ 0) (hkill : ∀ m : M, t • m = 0) :
    Positive F (ord p (F.θ t)) M r := by
  have hc := (refined_iff_concrete F).mp h
  clear h
  induction hc with
  | zero B => exact .zero B
  | @step A B _ _ _ _ c b hb hbn f g hf hfg hg _ ih =>
    have hp : Positive F (ord p (F.θ t)) A c := by
      apply ih
      intro a
      apply hf
      rw [map_smul,hkill,map_zero]
    by_cases hpos : 0 < ord p (F.θ b)
    · have hle : ord p (F.θ b) ≤ ord p (F.θ t) := by
        apply (pair_criterion F hb hbn ht hn).mp
        obtain ⟨y,hy⟩ := hg ((pairIdeal F b).mkQ 1)
        rw [← hy,← map_smul,hkill,map_zero]
      exact .step hb hbn hpos hle f g hf hfg hg hp
    · have he : ord p (F.θ b) = 0 := le_antisymm (le_of_not_gt hpos) (Cyc.nonneg F b)
      have hs : Function.Surjective f := by
        intro y
        change y ∈ LinearMap.range f
        rw [hfg,LinearMap.mem_ker]
        obtain ⟨a,ha,hae⟩ := pair_generator F hb hbn (g y)
        by_cases ha0 : a = 0
        · rw [← hae,ha0,zero_smul]
        · rw [← hae,pair_criterion F hb hbn ha ha0,he]
          exact Cyc.nonneg F a
      rw [he,add_zero]
      exact positive_equiv F (LinearEquiv.ofBijective f ⟨hf,hs⟩) hp

/-- A nonpositive total would force the unit bracket to kill every element. -/
theorem refined_pos [Nontrivial M] (h : Refined F M r) : 0 < r := by
  by_contra! hle
  obtain ⟨m,hm⟩ := exists_ne (0 : M)
  have hk := refined_kill F h F.T.one_mem (by simpa [ord] using hle) m
  exact hm ((one_smul F.A m).symm.trans hk)

theorem refined_length_pos [Nontrivial M] (h : Refined F M r) : 0 < length F M := by
  rw [Sized.eq_length F (refined_sized F h)]
  exact refined_pos F h

end
end Global366.Jet.L62

#check Global366.Jet.L62.Positive.step
#check Global366.Jet.L62.positive_of_refined
#print axioms Global366.Jet.L62.positive_equiv
#print axioms Global366.Jet.L62.positive_refined
#print axioms Global366.Jet.L62.positive_of_refined
#print axioms Global366.Jet.L62.refined_pos
#print axioms Global366.Jet.L62.refined_length_pos
