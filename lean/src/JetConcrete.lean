import JetPairEquiv

/-! Filtrations whose target factors are literally A/(p,t), with
an intrinsic sum computed from their chosen threshold brackets. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} (F : Fontaine p)


inductive Concrete : (M : Type) → [AddCommGroup M] → [Module F.A M] → ℝ → Prop where
  | zero (M : Type) [AddCommGroup M] [Module F.A M] [Subsingleton M] :
      Concrete M 0
  | step {M N : Type} [AddCommGroup M] [Module F.A M] [AddCommGroup N] [Module F.A N]
      {c : ℝ} {t : F.A} (ht : t ∈ F.T) (hn : t ≠ 0)
      (f : M →ₗ[F.A] N) (g : N →ₗ[F.A] pairMod F t)
      (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
      (hg : Function.Surjective g) (h : Concrete M c) :
      Concrete N (c + ord p (F.θ t))

variable {M : Type} [AddCommGroup M] [Module F.A M] {r v : ℝ}

theorem refined_iff_concrete : Refined F M r ↔ Concrete F M r := by
  constructor
  · intro h
    induction h with
    | zero N => exact .zero N
    | step f g hf hfg hg _ hp u hgen hkill hatt ih =>
      obtain ⟨t,ht,hn,he⟩ := hatt
      obtain ⟨e,_⟩ := pair_equiv F _ u hp hgen hkill ht hn he
      rw [← he]
      refine .step ht hn f (e.symm.toLinearMap.comp g) hf ?_ (e.symm.surjective.comp hg) ih
      rw [hfg]
      ext x
      simp
  · intro h
    induction h with
    | zero N => exact .zero N
    | step ht hn f g hf hfg hg _ ih => exact refined_pair_step F ht hn f g hf hfg hg ih

theorem concrete_unique (h : Concrete F M r) (h' : Concrete F M v) : r = v :=
  refined_unique F ((refined_iff_concrete F).mpr h) ((refined_iff_concrete F).mpr h')

end
end Global366.Jet


#check Global366.Jet.Concrete.step
#check Global366.Jet.refined_iff_concrete
#print axioms Global366.Jet.refined_iff_concrete
#print axioms Global366.Jet.concrete_unique
