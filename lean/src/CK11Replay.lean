import CK11Square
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

theorem concatenate (x : Chain Γ Δ j a) (y : Chain Δ Ξ l b) :
    Chain Γ Ξ (fun i => j i ∘ l i) (a+b) := by
  induction y with
  | start => rw [add_zero]; exact x
  | step _ e m ih => rw [← add_assoc]; exact ih.step e m

/-- An installation retains its extra body on the new assignment. Every
extension of the base admits a replay with fresh variables. -/
def Replay (Γ : Ctx T P) (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (a : Asymptotic u) :=
  Γ.Ext Δ j ∧
  ∃ c : ∀ i, Body (T.lab i) (Q i),
    (∀ᶠ i in u, Δ.b i = (Γ.b i).comap (j i) + c i) ∧
    ∀ {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      (Ξ : Ctx T D) (k : ∀ i, D i → P i), Γ.Ext Ξ k →
      ∃ (W : α → Type) (_ : ∀ i, Finite (W i)) (_ : ∀ i, Nonempty (W i))
        (Ω : Ctx T W) (r : ∀ i, W i → Q i) (v : ∀ i, W i → D i),
        Chain Ξ Ω v a ∧
        ∀ᶠ i in u, FibreSquare (Δ.A i) (Ξ.A i) (Ω.A i) (j i) (k i) (r i) (v i) ∧
          Ω.b i = (Ξ.b i).comap (v i) + (c i).comap (r i)

theorem replay_empty (Γ : Ctx T P) : Replay Γ Γ (fun _ => id) 0 := by
  refine ⟨Γ.ext_refl,fun _ => 0,.of_forall fun _ => by simp,?_⟩
  intro D _ _ Ξ k e
  refine ⟨D,_,_,Ξ,k,fun _ => id,.start,?_⟩
  filter_upwards [e.local'] with i h
  refine ⟨⟨rfl,?_,?_⟩,by simp⟩
  · intro x y hy
    exact ⟨y,⟨hy.symm,rfl⟩,fun _ e => e.2⟩
  · intro J v w
    exact ⟨fun s => ⟨h s,s⟩,And.right⟩

/-- Recover the other extension map using the shared original body.
There is no subtraction in the space of bodies. -/
theorem replay_ext {W : α → Type} [∀ i, Finite (W i)] [∀ i, Nonempty (W i)]
    {Ω : Ctx T W} {r : ∀ i, W i → Q i} {v : ∀ i, W i → D i}
    {c : ∀ i, Body (T.lab i) (Q i)}
    (hc : ∀ᶠ i in u, Δ.b i = (Γ.b i).comap (j i) + c i) (e : Γ.Ext Ξ k)
    (m : ∀ᶠ i in u, FibreSquare (Δ.A i) (Ξ.A i) (Ω.A i) (j i) (k i) (r i) (v i) ∧
      Ω.b i = (Ξ.b i).comap (v i) + (c i).comap (r i)) : Δ.Ext Ω r := by
  constructor
  · filter_upwards [m] with i h
    exact fun J x y z => ((h.1.rel J x y).mp z).1
  · filter_upwards [hc,e.more,m] with i h add w
    obtain ⟨d,hd⟩ := add
    exact ⟨d.comap (v i),by rw [w.2,h,hd,Body.comap_add,Body.comap_add,
      Body.comap_comap,Body.comap_comap,w.1.commute,add_right_comm]⟩

theorem replay_more (x : Replay Γ Δ j a) (y : Replay Δ Ξ l b) :
    Replay Γ Ξ (fun i => j i ∘ l i) (a+b) := by
  obtain ⟨e,c,hc,f⟩ := x
  obtain ⟨g,d,hd,h⟩ := y
  refine ⟨e.trans g,fun i => (c i).comap (l i) + d i,?_,?_⟩
  · filter_upwards [hc,hd] with i p q
    rw [q,p,Body.comap_add,Body.comap_comap,add_assoc]
  intro R _ _ Λ z ez
  obtain ⟨U,fu,nu,Ω,r,v,ca,sq⟩ := f Λ z ez
  obtain ⟨V,fv,nv,Θ,w,t,cb,sw⟩ := h Ω r (replay_ext hc ez sq)
  refine ⟨V,fv,nv,Θ,w,fun i => v i ∘ t i,concatenate ca cb,?_⟩
  filter_upwards [sq,sw,g.local'] with i s s' i'
  refine ⟨paste s.1 s'.1 i',?_⟩
  rw [s'.2,s.2,Body.comap_add,Body.comap_add,Body.comap_comap,Body.comap_comap,
    Body.comap_comap,s'.1.commute,add_assoc]
end
end Erdos366.RemovalGate
