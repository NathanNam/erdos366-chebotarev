import CL11Attach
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
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D W V : α → Type}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
    {Δ : Ctx T Q} {F : Ctx T D} {Ω : Ctx T W} {Ξ : Ctx T V}

variable {Λ X : Type} [AddCommGroup X] {A : Λ → α → Type} [∀ l i, AddCommGroup (A l i)]

/-- Read the whole old schedule (including any output maps) and then
one tap or other ordinary request on the separate right assignment. -/
def withRight (q : List (Request T P ⊕ Λ)) (p : Request T D) :
    List (Request T (fun i => P i × D i) ⊕ Λ) :=
  q.map (Sum.map (Erdos366.ReadingGate.along (fun _ => Prod.fst)) id) ++
    [.inl (Erdos366.ReadingGate.along (fun _ => Prod.snd) p)]

/-- The right factor stays independent after every prefix. In the
induction the auxiliary assignment of the old list changes, whereas
the right factor itself does not. -/
theorem split_bill (g : ∀ l i, X →+ A l i) (d : Λ → ℝ) (q : List (Request T P ⊕ Λ))
    (p : Request T D) {e : ∀ i, W i ≃ Q i × D i}
    (iso : (Δ.prod F).Iso Ω e) (j : ∀ i, Q i → P i) (x : ∀ i, Q i → X) :
    billOf T g d (withRight q p) Ω (fun i w => (j i (e i w).1,(e i w).2))
      (fun i w => x i (e i w).1) =
    billOf T g d q Δ j x + F.inc p.probe p.port := by
  induction q generalizing Q W with
  | nil =>
    simp only [withRight,List.map_nil,List.nil_append,billOf,add_zero,zero_add]
    exact (iso.inc p.probe (fun i z => p.port i z.2)).trans (Δ.inc_prod_right F p.probe p.port)
  | cons b q ih =>
    have push : withRight (b :: q) p =
        Sum.map (Erdos366.ReadingGate.along (fun _ => Prod.fst)) id b :: withRight q p := rfl
    rw [push]
    cases b with
    | inl b =>
      let t := fun i => b.port i ∘ j i
      simp only [Sum.map_inl,billOf,add_assoc]
      refine congrArg₂ (· + ·) ?_ ?_
      · exact (iso.inc b.probe (fun i z => t i z.1)).trans (Δ.inc_prod_left F b.probe t)
      exact ih (attach_left iso b.probe t) (fun i => j i ∘ Prod.fst) (fun i => x i ∘ Prod.fst)
    | inr l =>
      let t := fun i => g l i ∘ x i
      have a := place_left iso (d l) t
      simp only [Sum.map_inr,id_eq,billOf,add_assoc]
      refine congrArg₂ (· + ·) ?_ (ih a j x)
      exact (congrArg₂ (· - ·) a.price iso.price).trans (by rw [Ctx.price_prod,Ctx.price_prod]; abel)

end
end Erdos366.DigitPrice
