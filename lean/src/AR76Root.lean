import AR76End
import AR76Ring

namespace Erdos366.QuotientTerm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {X ι β R : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    [Ring R] {A : Env X} {I : Sector} {S b : ℝ}
    {t : Tree β Unit} {x : β → X → Vec ι} {a₀ : β → ℝ}

/-- Quotients of an integral coefficient ring in a chosen additive basis.
The scale H is fixed to the source prescription for this depth. -/
theorem ring_shadows (e : Vec ι ≃+ R) (hS : 1 ≤ S) (hb : 0 ≤ b)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) :
    let H := 3^depth t * b
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y) (p : Path A B)
      (v : Y → Vec ι), Form I S H (fun _ => coordinates e) x t p v ∧
        B.Typed (rootSector t) v ∧
        (∀ y, Bound (sizeCost S (fun _ => coordinates e) a₀ t) (v y)) ∧
        Priced S H x t p v ∧
        ∀ {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
          {s : ℝ}, 0 ≤ s → ∀ {w : W.Val (fun _ => Y)}, W.Sees (p.read T s) w →
        ∀ {G : α → Type} [∀ i, Finite (G i)] [∀ i, Ring (G i)] (π : ∀ i, R →+* G i),
          let f : Unit → ∀ i, G i →+ G i →+ G i := fun _ _ => AddMonoidHom.mul
          let y := fun n => image W (backVal W p w) (reduced e π) (x n)
          Covers W I f y (s*H) t (image W w (reduced e π) v) ∧
          ∀ z, Realizes W I f y t z → W.At (up (s*b)) (image W w (reduced e π) v - z) := by
  intro H
  have hH : 0 ≤ H := by unfold H; positivity
  obtain ⟨Y,_,_,B,p,v,form,tv,sv,price,ho⟩ :=
    finite_shadows (fun _ => coordinates e) hS hH ht hx
  refine ⟨Y,_,_,B,p,v,form,tv,sv,price,?_⟩
  intro α u T W s hs w hw G _ _ π f y
  have c := ho hs hw (reduced e π) f (ring_rule e π)
  exact ⟨c,fun _ h => source_height hs hb c h⟩

end
end Erdos366.QuotientTerm
