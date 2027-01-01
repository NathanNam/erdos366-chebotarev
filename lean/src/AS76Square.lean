import AR76Root

namespace Erdos366.BaseChange
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm
open scoped Classical
open Filter

variable {X Y Z U V W ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z] [Fintype U] [Nonempty U] [Fintype V] [Nonempty V]
    [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]
    {A : Env X} {B : Env Y} {C : Env Z} {D : Env U} {E : Env V} {G : Env W}
    {I J : Sector} {H S s a : ℝ} {p : Path A B} {p' : Path D E} {q : Path B C} {q' : Path E G}
    {σ : U → X} {τ : V → Y} {ρ : W → Z}

/-- The new assignments are the full pullback, with the induced sector relations.
The same path prices every extension by an arbitrary extra body. -/
structure Square (p : Path A B) (p' : Path D E) (σ : U → X) (τ : V → Y) : Prop where
  lower : D.Local A σ
  upper : E.Local B τ
  over : p.back ∘ τ = σ ∘ p'.back
  glue : ∀ u y, p.back y = σ u → ∃! v, p'.back v = u ∧ τ v = y
  reflect : ∀ ⦃J v w⦄, D.rel J (p'.back v) (p'.back w) → B.rel J (τ v) (τ w) → E.rel J v w
  fees : ∀ L s, p'.seeds L s = p.seeds L s
  bodies : ∀ {L : PriceModel} (b : Body L X) (c : Body L U) (s : ℝ),
    p'.body (b.comap σ + c) s = (p.body b s).comap τ + c.comap p'.back
  reads : ∀ {α : Type} {u : Ultrafilter α} (T : Series u) (s : ℝ),
    p'.read T s = (p.read T s).comap (fun _ => τ)

theorem unit_square (h : D.Local A σ) : Square (stay A) (stay D) σ σ := by
  refine ⟨h,h,rfl,?_,fun _ _ _ e _ => e,fun _ _ => rfl,?_,?_⟩
  · intro u y hy
    exact ⟨u,⟨rfl,hy.symm⟩,fun _ e => e.1⟩
  · intro L b c s
    simp [stay]
  · intro α u T s
    exact (Read.comap_bot (.of_forall fun _ => h)).symm

omit [Fintype X] [Nonempty X] [Fintype U] [Nonempty U] in
theorem square_follow (a : Square p p' σ τ) (b : Square q q' τ ρ) :
    Square (follow p q) (follow p' q') σ ρ := by
  refine ⟨a.lower,b.upper,?_,?_,?_,?_,?_,?_⟩
  · funext w
    exact (congrArg p.back (congrFun b.over w)).trans (congrFun a.over (q'.back w))
  · intro u z hz
    obtain ⟨v,⟨ev,et⟩,hv⟩ := a.glue u (q.back z) hz
    obtain ⟨w,⟨ew,er⟩,hw⟩ := b.glue v z et.symm
    refine ⟨w,⟨(congrArg p'.back ew).trans ev,er⟩,?_⟩
    rintro w' ⟨e,f⟩
    apply hw
    exact ⟨hv _ ⟨e,(congrFun b.over w').symm.trans (congrArg q.back f)⟩,f⟩
  · intro K w w' hd hc
    apply b.reflect _ hc
    apply a.reflect hd
    have e := q.local_map hc
    change B.rel K ((q.back ∘ ρ) w) ((q.back ∘ ρ) w') at e
    rw [b.over] at e
    exact e
  · intro L s
    simp only [follow,a.fees,b.fees]
  · intro L x c s
    simp only [follow,a.bodies,b.bodies,Body.comap_comap]
  · intro α u T s
    simp only [follow,a.reads,b.reads]
    rw [Read.comap_sup (.of_forall fun _ => b.upper),
      Read.comap_comap (.of_forall fun _ => a.upper) (.of_forall fun _ => q'.local_map),
      Read.comap_comap (.of_forall fun _ => q.local_map) (.of_forall fun _ => b.upper)]
    have h : (fun w => q.back (ρ w)) = fun w => τ (q'.back w) := b.over
    rw [h]

end
end Erdos366.BaseChange
