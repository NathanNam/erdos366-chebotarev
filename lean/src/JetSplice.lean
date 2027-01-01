import JetFiltration

/-! Glue filtrations across a short exact sequence. Pulling back one
stage of the quotient filtration preserves its cyclic factor. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} (F : Fontaine p)

section
variable {M N P : Type} [AddCommGroup M] [Module F.A M] [AddCommGroup N] [Module F.A N]
    [AddCommGroup P] [Module F.A P]

theorem refined_equiv (e : M ≃ₗ[F.A] N) {c : ℝ} (h : Refined F M c) : Refined F N c := by
  cases h with
  | zero =>
    let _ : Subsingleton N := ⟨fun x y => e.symm.injective (Subsingleton.elim _ _)⟩
    exact .zero N
  | step f g hf hfg hg hM hp u hgen hkill hatt =>
    refine .step (e.toLinearMap.comp f) (g.comp e.symm.toLinearMap) (e.injective.comp hf)
      ?_ (hg.comp e.symm.surjective) hM hp u hgen hkill hatt
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply,LinearEquiv.coe_coe,← LinearMap.mem_ker,← hfg]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,(e.symm_apply_apply _).symm⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,e.eq_symm_apply.mp hy⟩

theorem pullback_exact {U W : Type} [AddCommGroup U] [Module F.A U]
    [AddCommGroup W] [Module F.A W] (f : M →ₗ[F.A] N) (g : N →ₗ[F.A] P)
    (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
    (hg : Function.Surjective g) (j : U →ₗ[F.A] P) (q : P →ₗ[F.A] W)
    (hj : Function.Injective j) (hjq : LinearMap.range j = LinearMap.ker q) :
    ∃ i : M →ₗ[F.A] LinearMap.ker (q.comp g), ∃ π : LinearMap.ker (q.comp g) →ₗ[F.A] U,
      Function.Injective i ∧ LinearMap.range i = LinearMap.ker π ∧ Function.Surjective π := by
  let A := LinearMap.ker (q.comp g)
  let i : M →ₗ[F.A] A := f.codRestrict A fun x => by
    have hx : f x ∈ LinearMap.ker g := hfg ▸ LinearMap.mem_range_self f x
    change q (g (f x)) = 0
    rw [LinearMap.mem_ker.mp hx,map_zero]
  let t : A →ₗ[F.A] LinearMap.range j := (g.domRestrict A).codRestrict _ fun a => by
    rw [hjq]
    exact a.property
  let e := LinearEquiv.ofInjective j hj
  let π := e.symm.toLinearMap.comp t
  have he (a : A) : j (π a) = g a.val :=
    congrArg Subtype.val (e.apply_symm_apply (t a))
  refine ⟨i,π,fun x y h => hf (congrArg Subtype.val h),?_,?_⟩
  · ext a
    have hm : π a = 0 ↔ a.val ∈ LinearMap.range f := by
      rw [← hj.eq_iff,he,map_zero,hfg,LinearMap.mem_ker]
    rw [LinearMap.mem_ker,hm]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,hx⟩
      exact ⟨x,Subtype.ext hx⟩
  · intro u
    obtain ⟨y,hy⟩ := hg (j u)
    have ha : y ∈ A := by
      change g y ∈ LinearMap.ker q
      rw [hy,← hjq]
      exact LinearMap.mem_range_self j u
    exact ⟨⟨y,ha⟩,hj ((he _).trans hy)⟩

theorem refined_exact (f : M →ₗ[F.A] N) (g : N →ₗ[F.A] P)
    (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
    (hg : Function.Surjective g) {c d : ℝ} (hM : Refined F M c) (hP : Refined F P d) :
    Refined F N (c + d) := by
  induction hP generalizing N with
  | zero =>
    have hs : Function.Surjective f := by
      intro y
      change y ∈ LinearMap.range f
      rw [hfg,LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    rw [add_zero]
    exact refined_equiv F (LinearEquiv.ofBijective f ⟨hf,hs⟩) hM
  | step j q hj hjq hq _ hp u hgen hkill hatt ih =>
    obtain ⟨i,π,hi,hiπ,hπ⟩ := pullback_exact F f g hf hfg hg j q hj hjq
    rw [← add_assoc]
    refine .step (LinearMap.ker (q.comp g)).subtype (q.comp g)
      (Submodule.subtype_injective _) (Submodule.range_subtype _) (hq.comp hg)
      (ih i π hi hiπ hπ) hp u hgen hkill hatt

end

section
variable {S : Type} [CommRing S] (up : F.A →+* S)
    {M N P : Type} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module S P]

def RRefined (M : Type) [AddCommGroup M] [Module S M] (r : ℝ) : Prop :=
  letI : Module F.A M := Module.compHom M up
  Refined F M r

theorem rrefined_sized {r : ℝ} (h : RRefined F up M r) : RSize F up M r := by
  let _ : Module F.A M := Module.compHom M up
  exact refined_sized F (M := M) h

theorem rrefined_exact (f : M →ₗ[S] N) (g : N →ₗ[S] P)
    (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
    (hg : Function.Surjective g) {c d : ℝ} (hM : RRefined F up M c) (hP : RRefined F up P d) :
    RRefined F up N (c + d) := by
  let _ : Module F.A M := Module.compHom M up
  let _ : Module F.A N := Module.compHom N up
  let _ : Module F.A P := Module.compHom P up
  let f' : M →ₗ[F.A] N :=
    { toFun := f, map_add' := map_add f, map_smul' := fun a x => map_smul f (up a) x }
  let g' : N →ₗ[F.A] P :=
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => map_smul g (up a) x }
  refine refined_exact F f' g' hf ?_ hg hM hP
  ext x
  change x ∈ LinearMap.range f ↔ x ∈ LinearMap.ker g
  rw [hfg]

end
end
end Global366.Jet

#print axioms Global366.Jet.refined_equiv
#print axioms Global366.Jet.pullback_exact
#print axioms Global366.Jet.refined_exact
#print axioms Global366.Jet.rrefined_sized
#print axioms Global366.Jet.rrefined_exact
