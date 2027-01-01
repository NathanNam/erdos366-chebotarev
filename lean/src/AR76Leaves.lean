import AR76Design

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
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]

omit [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι] in
theorem enter (hx : Inputs A x a₀ t) {z : W.Val (fun _ => X)}
    (hz : W.Assigns (fun _ => A) z) (φ : ∀ i, Vec ι →+ G i) :
    Available W (fun n => image W z φ (x n)) t := by
  induction t with
  | leaf D n =>
    let g : ∀ i, Vec ι → G i := fun i => φ i
    exact World.has_tap.mpr ⟨(hz.typed (.of_forall fun _ => hx.1)).map g,
      (hz.zero.map (fun _ => x n)).map g⟩
  | node _ _ _ _ il ir => exact ⟨il hx.1,ir hx.2⟩

omit [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι] in
theorem leaves_available (hx : Inputs A x a₀ t) {z : W.Val (fun _ => Y)}
    (hz : W.Sees (p.read T s) z) (φ : ∀ i, Vec ι →+ G i) :
    Available W (fun n => image W (backVal W p z) φ (x n)) t :=
  enter hx (hz.assigns.map (.of_forall fun _ => p.local_map)) φ

end
end Erdos366.QuotientTerm
