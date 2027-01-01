import CK11Final
namespace Erdos366.DigitPrice
open Erdos366.MixedGate
open Erdos366.Projection Erdos366.RegisterGate
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RemovalGate Erdos366.DualGate

/-- Pass a square over the original base to a square over the base
times an independent factor. The new component is forced by the base. -/
theorem extra_square {X Y Z U W : Type}
    {A : Env X} {B : Env Y} {C : Env Z} {H : Env U} {M : Env W}
    {f : Y → X} {k : U → X × Z} {r : W → Y} {v : W → U}
    (loc : H.Local (A.prod C) k)
    (sq : FibreSquare B H M f (Prod.fst ∘ k) r v) :
    FibreSquare (B.prod C) H M (Prod.map f id) k
      (fun w => (r w,(k (v w)).2)) v := by
  refine ⟨?_,?_,?_⟩
  · funext w
    exact Prod.ext (congrFun sq.commute w) rfl
  · rintro ⟨y,z⟩ t h
    obtain ⟨w,⟨e,g⟩,un⟩ := sq.fill y t (congrArg Prod.fst h)
    refine ⟨w,⟨Prod.ext e ?_,g⟩,?_⟩
    · exact (congrArg (fun x => (k x).2) g).trans (congrArg Prod.snd h.symm)
    · exact fun a p => un a ⟨congrArg Prod.fst p.1,p.2⟩
  · intro J a b
    rw [sq.rel]
    exact ⟨fun p => ⟨⟨p.1,(loc p.2).2⟩,p.2⟩,fun p => ⟨p.1.1,p.2⟩⟩

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D W V : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {F : Ctx T D} {Ω : Ctx T W} {Ξ : Ctx T V}

/-- Choose the old installation without digits, then keep those exact
witnesses on the product. Every later replay leaves the digit term in
the base body, including when the later extension reads those digits. -/
theorem independent_replay {j : ∀ i, Q i → P i} {a : Asymptotic u}
    (p : Replay Γ Δ j a) (F : Ctx T D) :
    Replay (Γ.prod F) (Δ.prod F) (fun i => Prod.map (j i) id) a := by
  obtain ⟨e,c,hc,go⟩ := p
  have hb : ∀ᶠ i in u, (Δ.prod F).b i =
      ((Γ.prod F).b i).comap (Prod.map (j i) id) + (c i).comap Prod.fst := by
    filter_upwards [hc] with i eq
    rw [Ctx.prod_b,Ctx.prod_b,eq,Body.comap_add,Body.comap_add,Body.comap_comap,
      Body.comap_comap,Body.comap_comap,add_right_comm]
    rfl
  refine ⟨⟨?_,hb.mono fun i h => ⟨_,h⟩⟩,fun i => (c i).comap Prod.fst,hb,?_⟩
  · filter_upwards [e.local'] with i h
    exact fun _ _ _ s => ⟨h s.1,s.2⟩
  intro V fv nv Ξ k l
  obtain ⟨W,fw,nw,Ω,r,v,q,sq⟩ := go Ξ _ ((Γ.prod_ext_left F).trans l)
  refine ⟨W,fw,nw,Ω,fun i w => (r i w,(k i (v i w)).2),v,q,?_⟩
  filter_upwards [l.local',sq] with i loc s
  refine ⟨extra_square loc s.1,?_⟩
  rw [Body.comap_comap]
  exact s.2

end
end Erdos366.DigitPrice
