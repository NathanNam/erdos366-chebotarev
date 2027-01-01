import AR76Build
import AR76Cover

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

variable {X Y Z ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z] [Fintype ι] [DecidableEq ι]
    {A : Env X} {B : Env Y} {C : Env Z} {I J : Sector} {H S s a : ℝ}
variable {t l k : Tree β δ} {m : δ} {F : δ → Law ι}
    {x : β → X → Vec ι} {a₀ : β → ℝ} {p : Path A B} {q : Path B C}
    {v : Y → Vec ι} {w : Z → Vec ι}

/-- The same four ingredients (enlarged space, typed output, seeds and readings)
work for every nonnegative scale and all compatible finite coefficient systems. -/
theorem finite_shadows (F : δ → Law ι) (hS : 1 ≤ S) (hH : 0 ≤ H)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y) (p : Path A B)
      (v : Y → Vec ι), Form I S H F x t p v ∧ B.Typed (rootSector t) v ∧
        (∀ y, Bound (sizeCost S F a₀ t) (v y)) ∧ Priced S H x t p v ∧
        ∀ {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
          {s : ℝ}, 0 ≤ s → ∀ {w : W.Val (fun _ => Y)}, W.Sees (p.read T s) w →
        ∀ {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
          (φ : ∀ i, Vec ι →+ G i) (f : δ → ∀ i, G i →+ G i →+ G i),
          Compatible F φ f →
          Covers W I f (fun n => image W (backVal W p w) φ (x n)) (s*H) t (image W w φ v) := by
  obtain ⟨Y,_,_,B,p,v,form,tv,sv,price,ho⟩ := construct F hS hH ht hx
  refine ⟨Y,_,_,B,p,v,form,tv,sv,price,?_⟩
  intro α u T W s hs w hw G _ _ φ f hf
  exact observed_covers ht hx ho hs hw φ f hf

end
end Erdos366.QuotientTerm
