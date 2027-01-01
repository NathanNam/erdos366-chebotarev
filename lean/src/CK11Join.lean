import CK11Replay
namespace Erdos366.RemovalGate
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

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {k : ∀ i, D i → P i} {l : ∀ i, D i → Q i}
    {a b : Asymptotic u}

/-- An eventual change of names has zero perturbation on arbitrary fresh
factors. No cardinality agreement is needed at the exceptional indices. -/
theorem rename_zero
    (h : ∀ᶠ i in u, ∃ e : Q i ≃ P i, ⇑e = j i ∧ (Δ.A i).IsIso (Γ.A i) e ∧
      Δ.b i = (Γ.b i).comap e) : Γ.Ext Δ j ∧ Margin Γ Δ j 0 := by
  have same : Δ.price = Γ.price := by
    apply Ctx.price_iso_of_eventually
    filter_upwards [h] with i hi
    obtain ⟨e,_,eq⟩ := hi
    exact ⟨e,eq⟩
  refine ⟨⟨?_,?_⟩,le_rfl,?_⟩
  · filter_upwards [h] with i hi
    obtain ⟨e,r,eq,_⟩ := hi
    rw [← r]
    exact fun J x y z => (eq J x y).mp z
  · filter_upwards [h] with i hi
    obtain ⟨e,r,_,eq⟩ := hi
    exact ⟨0,by rw [← r,eq,add_zero]⟩
  intro R _ _ C c hc _
  have eq : amount Δ C (moved (T := T) j c) = amount Γ C c := by
    apply Asymptotic.mk_congr
    filter_upwards [h,hc] with i hi sep
    obtain ⟨e,r,eq,w⟩ := hi
    let d : Q i × R i ≃ P i × R i := Equiv.prodCongr e (Equiv.refl _)
    have iso : ((Δ.A i).prod (C i)).IsIso ((Γ.A i).prod (C i)) d :=
      fun J x y => and_congr (eq J x.1 y.1) Iff.rfl
    have t := Costs.cost_iso iso sep
    rw [Body.comap_add,Body.comap_comap] at t
    rw [w,Body.comap_comap]
    unfold moved
    rw [← r]
    exact t
  rw [eq,same,sub_self,abs_zero]

/-- The two orders differ only by a change of names. Use the second
chain on the first assignment, keeping both prices and the same budget. -/
theorem join_replays (left : Replay Γ Δ j a) (right : Replay Γ Ξ k b) :
    ∃ (W : α → Type) (_ : ∀ i, Finite (W i)) (_ : ∀ i, Nonempty (W i))
      (Ω : Ctx T W) (r : ∀ i, W i → Q i) (v : ∀ i, W i → D i),
      Chain Δ Ω r b ∧ Chain Ξ Ω v a ∧
      ∀ᶠ i in u, FibreSquare (Δ.A i) (Ξ.A i) (Ω.A i) (j i) (k i) (r i) (v i) := by
  obtain ⟨e,c,hc,f⟩ := left
  obtain ⟨g,d,hd,h⟩ := right
  obtain ⟨W,fw,nw,Ω,v,r,cr,sq⟩ := h Δ j e
  obtain ⟨V,fv,nv,Λ,p,q,cq,sw⟩ := f Ξ k g
  have pick : ∀ i, ∃ m : W i → V i,
      (FibreSquare (Ξ.A i) (Δ.A i) (Ω.A i) (k i) (j i) (v i) (r i) ∧
       FibreSquare (Δ.A i) (Ξ.A i) (Λ.A i) (j i) (k i) (p i) (q i)) →
      ∃ y : W i ≃ V i, ⇑y = m ∧ (Ω.A i).IsIso (Λ.A i) y ∧
        p i ∘ y = r i ∧ q i ∘ y = v i := by
    intro i
    by_cases b : FibreSquare (Ξ.A i) (Δ.A i) (Ω.A i) (k i) (j i) (v i) (r i) ∧
       FibreSquare (Δ.A i) (Ξ.A i) (Λ.A i) (j i) (k i) (p i) (q i)
    · obtain ⟨y,w⟩ := compare_square (mirror b.1) b.2
      exact ⟨y,fun _ => ⟨y,rfl,w⟩⟩
    · exact ⟨fun _ => Classical.choice (nv i),fun z => (b z).elim⟩
  choose m hm using pick
  have si : ∀ᶠ i in u, ∃ y : W i ≃ V i, ⇑y = m i ∧
      (Ω.A i).IsIso (Λ.A i) y ∧ Ω.b i = (Λ.b i).comap y ∧ q i ∘ m i = v i := by
    filter_upwards [hc,hd,sq,sw] with i ec ed s t
    obtain ⟨y,rwY,iso,pr,qv⟩ := hm i ⟨s.1,t.1⟩
    refine ⟨y,rwY,iso,?_,rwY ▸ qv⟩
    rw [s.2,t.2,Body.comap_add,Body.comap_comap,Body.comap_comap,pr,qv,
      ec,ed,Body.comap_add,Body.comap_add,Body.comap_comap,Body.comap_comap,
      s.1.commute,add_right_comm]
  have z : Λ.Ext Ω m ∧ Margin Λ Ω m 0 := by
    apply rename_zero
    filter_upwards [si] with i hi
    obtain ⟨y,ey,iso,w,_⟩ := hi
    exact ⟨y,ey,iso,w⟩
  have stepDone := cq.step z.1 z.2
  rw [add_zero] at stepDone
  refine ⟨W,fw,nw,Ω,r,fun i => q i ∘ m i,cr,stepDone,?_⟩
  filter_upwards [si,sq] with i hi s
  obtain ⟨_,_,_,_,w⟩ := hi
  rw [w]
  exact mirror s.1
end
end Erdos366.RemovalGate
