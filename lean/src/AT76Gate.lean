import AT76Stable

namespace Erdos366.TapPrice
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
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}

variable {β δ : Type} {t : Tree β δ}
    {m : δ → ∀ i, G i →+ G i →+ G i} {z : β → ∀ i, P i → G i}


theorem gate_eval {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    {r : Tree β δ} {k : δ} (ht : Ordered I (.node J k t r))
    (a : Stable Γ I m z t x) (b : Stable Γ I m z r y) :
    let w := fun i p => m k i (x i p) (y i p)
    Γ.Supplies (chip T G I J d) w ∧
    Stable (Γ.att (chip T G I J d) w) I m (pull z (fun _ => Prod.fst)) (.node J k t r)
      (get P T G I J d) := by
  intro w
  have f := product_floor (inside ht.2.2.1) (inside ht.2.2.2) a.1 b.1 (m k)
  let R := chip T G I J d
  have e := Γ.att_ext R w
  obtain ⟨g,s⟩ := node_floor (d := d) Γ w I J
  refine ⟨chip_free ht.1 f,g,?_⟩
  intro Q _ _ Δ j u
  have l := e.trans u
  refine ⟨_,_,a.2 l,b.2 l,?_⟩
  let v := fun i q => w i (j i q).1
  let t' := fun i => get P T G I J d i ∘ j i
  exact fragment_port (x := v) (y := t') hd ht.1 (floor_pull g u) (f.1.ext l) (s.ext u)

end
end Erdos366.TapPrice
