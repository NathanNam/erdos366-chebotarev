import AS76Transport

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

variable {t : Tree β δ} {F : δ → Law ι} {x : β → X → Vec ι} {v : Y → Vec ι}
    {r : Design} {a₀ : β → ℝ}

/-- Insert one zero tap per leaf occurrence. -/
def floors (L : PriceModel) (x : β → X → Vec ι) : Tree β δ → Body L X
  | .leaf _ n => tap L 0 (x n)
  | .node _ _ l k => floors L x l + floors L x k

variable {L : PriceModel}

omit [Nonempty X] [Fintype ι] [DecidableEq ι] in
theorem with_floors (b : Body L X) (x : β → X → Vec ι) (t : Tree β δ) :
    FloorLeaves (b+floors L x t) x t := by
  induction t generalizing b with
  | leaf J n =>
    have u : Holds (tap L 0 (x n)) (tap L 0 (x n)) := le_of_eq (tap_add_self ..)
    exact u.left b
  | node _ _ _ _ l k =>
    rw [floors,← add_assoc]
    exact ⟨by rw [add_right_comm]; exact l _,k _⟩

omit [Nonempty X] [Nonempty U] [Fintype ι] [DecidableEq ι] in
theorem inherited {b : Body L X} (h : FloorLeaves b x t) (σ : U → X) (c : Body L U) :
    FloorLeaves (b.comap σ + c) (replace σ x) t := by
  induction t with
  | leaf J n =>
    have v : Holds b (tap L 0 (x n)) := h
    have m := v.comap σ
    rw [Body.comap_tap] at m
    exact m.right c
  | node _ _ _ _ l k => exact ⟨l h.1,k h.2⟩

end
end Erdos366.BaseChange
