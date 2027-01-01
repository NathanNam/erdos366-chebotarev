import L63End
import L62End

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Global366 Global366.SymStep Global366.Jet
open Global366.Jet.L62 Global366.Jet.L63 OAI.NumberTheory.Beal.Jets

section
variable {S : Type} [CommRing S]

/-- Exact sequence S/J → S/I → S/(I+(a)), where J is the colon ideal. -/
theorem scalar_exact (I J : Ideal S) (a : S) (hc : ∀ z : S, a*z ∈ I ↔ z ∈ J) :
    let K := I ⊔ Ideal.span ({a} : Set S)
    ∃ f : (S ⧸ J) →ₗ[S] (S ⧸ I), ∃ g : (S ⧸ I) →ₗ[S] (S ⧸ K),
      Function.Injective f ∧ LinearMap.range f = LinearMap.ker g ∧ Function.Surjective g := by
  let K := I ⊔ Ideal.span ({a} : Set S)
  have hJI : J ≤ Submodule.comap (LinearMap.mulLeft S a) I := fun z hz => (hc z).mpr hz
  have hIK : I ≤ K := le_sup_left
  let f := J.mapQ I (LinearMap.mulLeft S a) hJI
  let g := Submodule.factor hIK
  have hf (x : S) : f (J.mkQ x) = I.mkQ (a*x) := rfl
  have hg (x : S) : g (I.mkQ x) = K.mkQ x := rfl
  refine ⟨f,g,?_,?_,Submodule.factor_surjective hIK⟩
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x
    obtain ⟨x,rfl⟩ := J.mkQ_surjective x
    rw [hf]
    intro hx
    exact (Submodule.Quotient.mk_eq_zero J).mpr ((hc x).mp
      ((Submodule.Quotient.mk_eq_zero I).mp hx))
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := J.mkQ_surjective x
      rw [LinearMap.mem_ker,hf,hg]
      exact (Submodule.Quotient.mk_eq_zero K).mpr
        ((show Ideal.span ({a} : Set S) ≤ K from le_sup_right)
          (Ideal.mem_span_singleton.mpr (dvd_mul_right a x)))
    · obtain ⟨y,rfl⟩ := I.mkQ_surjective y
      rw [LinearMap.mem_ker,hg]
      intro hy
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero K).mp hy)
      obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hv
      refine ⟨J.mkQ z,?_⟩
      rw [hf,map_add,show I.mkQ u = 0 from (Submodule.Quotient.mk_eq_zero I).mpr hu,zero_add]
end

variable {p : Nat.Primes} (F : Fontaine p)

theorem refined_right {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module F.A M] [Module F.A N] [Module F.A P]
    (f : M →ₗ[F.A] N) (g : N →ₗ[F.A] P)
    (hf : Function.Injective f) (he : LinearMap.range f = LinearMap.ker g)
    (hg : Function.Surjective g) {c d : ℝ} (hm : Refined F M c) (hn : Refined F N d) :
    Refined F P (d-c) := by
  let _ := fp_refined F hm
  have hfg : (LinearMap.ker g).FG := he ▸ Submodule.fg_range f
  obtain ⟨e,he'⟩ := (sub_and_quot F hn _ hfg).2
  have hr := refined_equiv F (g.quotKerEquivOfSurjective hg) he'
  have h := exact_add F f g hf he hg hm hr
  rw [← (refined_sized F hn).eq_length F, ← (refined_sized F hm).eq_length F, h,
      add_sub_cancel_left, (refined_sized F hr).eq_length F]
  exact hr

theorem rrefined_right {S : Type} [CommRing S] (up : F.A →+* S)
    {M N P : Type} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module S P] (f : M →ₗ[S] N) (g : N →ₗ[S] P)
    (hf : Function.Injective f) (he : LinearMap.range f = LinearMap.ker g)
    (hg : Function.Surjective g) {c d : ℝ} (hm : RRefined F up M c)
    (hn : RRefined F up N d) : RRefined F up P (d-c) := by
  let _ : Module F.A M := Module.compHom M up
  let _ : Module F.A N := Module.compHom N up
  let _ : Module F.A P := Module.compHom P up
  let f' : M →ₗ[F.A] N :=
    { toFun := f, map_add' := map_add f, map_smul' := fun a x => map_smul f (up a) x }
  let g' : N →ₗ[F.A] P :=
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => map_smul g (up a) x }
  refine refined_right F f' g' hf ?_ hg hm hn
  ext x
  change x ∈ LinearMap.range f ↔ x ∈ LinearMap.ker g
  rw [he]

theorem quotient_refined {S : Type} [CommRing S] [Algebra F.A S]
    (I J : Ideal S) (a : S) (hc : ∀ z : S, a*z ∈ I ↔ z ∈ J)
    {c d : ℝ} (hj : RRefined F (algebraMap F.A S) (S ⧸ J) c)
    (hi : RRefined F (algebraMap F.A S) (S ⧸ I) d) :
    RRefined F (algebraMap F.A S) (S ⧸ (I ⊔ Ideal.span ({a} : Set S))) (d-c) := by
  obtain ⟨f,g,hf,he,hg⟩ := scalar_exact I J a hc
  exact rrefined_right F (algebraMap F.A S) f g hf he hg hj hi

end
end Erdos366.Cyclic
