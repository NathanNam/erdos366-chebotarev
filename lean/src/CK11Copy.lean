import CK11Site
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
theorem select_large {α : Type} {u : Ultrafilter α} {D : α → Type} [∀ i, Nonempty (D i)]
    {P : ∀ i, D i → Prop} (h : ∀ᶠ i in u, ∃ y, P i y) :
    ∃ f : ∀ i, D i, ∀ᶠ i in u, P i (f i) := by
  refine ⟨fun i => if e : ∃ y, P i y then e.choose else Classical.choice inferInstance,?_⟩
  filter_upwards [h] with i e
  rw [dite_eq_left e]
  exact e.choose_spec

variable {X Y ι β α : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y} {p : Path A B}
    {I : Sector} {H S s h : ℝ} {t : Tree β Unit} {x : β → X → Vec ι}
    {v : Y → Vec ι} {r : Design} {a₀ : β → ℝ}
    {u : Ultrafilter α} {T : Series u} {P : α → Type} [∀ i, Fintype (P i)]
    [∀ i, Nonempty (P i)] {Γ : Ctx T P} {f : ∀ i, P i → X}
    {R : Type} [Ring R]

/-- The chosen copy, including the leaf pads, can be added on either
side of an unrelated extension without changing the other factors. -/
theorem copy_again (basis : Vec ι ≃+ R)
    (a : Layout I S H (fun _ => Erdos366.QuotientTerm.coordinates basis) r x t p v)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) (hS : 1 ≤ S) (hH : 0 ≤ H)
    (loc : Γ.Local (fun _ => A) f) (zero : AtZero Γ f) (hs : 0 ≤ s)
    {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)}
    (same : Same p f Γ k I S H (fun _ => Erdos366.QuotientTerm.coordinates basis) r x t v)
    (run : Launched Γ k (fun _ => s) f x t Δ) :
    Replay Γ Δ (fun i => (k i).run.back) (Erdos366.BaseChange.error u ι t (fun _ => s) H S) := by
  let c := fun i => (p.body (floors (T.lab i) x t) s).comap (k i).top
  refine ⟨extends_ctx same run,c,?_,?_⟩
  · filter_upwards [same] with i h
    rw [congrFun run.2 i]
    exact launch_body h.1 x t (Γ.b i) s
  intro D fd nd Ξ j e
  let fq : ∀ i, Fintype (D i) := fun i => Fintype.ofFinite _
  have sup := original_supply zero x t
  obtain ⟨v',match',go⟩ := in_extension a ht hx hS hH loc sup e
  obtain ⟨Λ,g⟩ := go (fun _ => s) (.of_forall fun _ => hs)
  have mg := Erdos366.TapPrice.uniform match' g.1 hS hH ht hx hs (supplied_ext sup e)
  have steps : Chain Ξ Λ (fun i => (v' i).run.back)
      (Erdos366.BaseChange.error u ι t (fun _ => s) H S) := by
    simpa only [zero_add,Function.id_comp] using
      (Chain.step (Chain.start (Γ := Ξ)) g.2.1 mg)
  have lifts : ∀ᶠ i in u, ∃ l : (v' i).V → (k i).V,
      FibreSquare (Δ.A i) (Ξ.A i) (Λ.A i) (k i).run.back (j i) l (v' i).run.back ∧
        Λ.b i = (Ξ.b i).comap (v' i).run.back + (c i).comap l := by
    filter_upwards [same,match',e.local'] with i d z e'
    rw [congrFun run.1 i,congrFun g.1.1 i,congrFun g.1.2 i]
    exact replay_site d.1 z.1 e' x t (Ξ.b i) s
  obtain ⟨l,hl⟩ := select_large lifts
  exact ⟨_,_,_,Λ,l,_,steps,hl⟩

end
end Erdos366.RemovalGate
