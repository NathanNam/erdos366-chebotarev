import AS76Square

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

/-- A list with a fresh factor Z is seen on the lifted space by retaining
the last coordinate. All values of the second factor are legal. -/
def along (p : Path A B) (Z : Type) (z : Y × Z) := (p.back z.1,z.2)

variable {q₀ : Path (A.prod C) E} {j : V → Y}

omit [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z] in
theorem product_iso (h : Square p q₀ Prod.fst j) :
    ∃ e : V ≃ Y × Z, E.IsIso (B.prod C) e ∧
      (Prod.fst ∘ e = j) ∧ (along p Z ∘ e = q₀.back) := by
  let f : V → Y × Z := fun v => (j v,(q₀.back v).2)
  have fst (v : V) : p.back (j v) = (q₀.back v).1 := congrFun h.over v
  have comm (v : V) : along p Z (f v) = q₀.back v := Prod.ext (fst v) rfl
  have hf : Function.Bijective f := by
    constructor
    · intro v w hv
      have e : q₀.back v = q₀.back w := (comm v).symm.trans ((congrArg _ hv).trans (comm w))
      exact (h.glue (q₀.back w) (j w) (fst w)).unique
        (show q₀.back v = q₀.back w ∧ j v = j w from ⟨e,congrArg Prod.fst hv⟩)
        (show q₀.back w = q₀.back w ∧ j w = j w from ⟨rfl,rfl⟩)
    · rintro ⟨y,z⟩
      obtain ⟨v,⟨a,b⟩,_⟩ := h.glue (p.back y,z) y rfl
      have ez := congrArg Prod.snd a
      exact ⟨v,Prod.ext b ez⟩
  refine ⟨Equiv.ofBijective f hf,?_,rfl,funext comm⟩
  intro K v w
  change E.rel K v w ↔ B.rel K (j v) (j w) ∧ C.rel K (q₀.back v).2 (q₀.back w).2
  refine ⟨fun e => ⟨h.upper e,(q₀.local_map e).2⟩,?_⟩
  rintro ⟨a,b⟩
  apply h.reflect _ a
  refine ⟨?_,b⟩
  rw [← fst,← fst]
  exact p.local_map a

variable {L : PriceModel}

omit [Fintype X] [Nonempty X] in
theorem product_price (h : Square p q₀ Prod.fst j) (b : Body L X)
    (c : Body L (X × Z)) (s : ℝ) (hs : (q₀.body (b.comap Prod.fst+c) s).Sep) :
    (q₀.body (b.comap Prod.fst+c) s).cost E =
      ((p.body b s).comap Prod.fst+c.comap (along p Z)).cost (B.prod C) := by
  obtain ⟨e,he,ej,ek⟩ := product_iso h
  have hb : q₀.body (b.comap Prod.fst+c) s =
      ((p.body b s).comap Prod.fst+c.comap (along p Z)).comap e := by
    rw [h.bodies,Body.comap_add,Body.comap_comap,Body.comap_comap,ej,ek]
  have ha := OAI.NumberTheory.Beal.Cone.costs.cost_iso he.symm hs
  rw [hb,Body.comap_comap,show (e : V → Y × Z) ∘ e.symm = id from funext e.apply_symm_apply,
      Body.comap_id] at ha
  exact hb ▸ ha.symm

end
end Erdos366.BaseChange
