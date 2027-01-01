import AR76Root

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


/-- One record of every plan and every raw bound, including both moduli and
all the sites at each occurrence. The record has no assignment variables. -/
inductive Design where
  | leaf
  | node (g : Plan) (a : ℝ) (left right : Design)

inductive Layout {β δ ι : Type} [Fintype ι] [DecidableEq ι]
    (I : Sector) (S H : ℝ) (F : δ → Law ι) :
    Design → ∀ {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
      {A : Env X} {B : Env Y}, (β → X → Vec ι) → Tree β δ → Path A B → (Y → Vec ι) → Prop where
  | leaf {X : Type} [Fintype X] [Nonempty X] {A : Env X}
      (x : β → X → Vec ι) (D : Sector) (n : β) :
      Layout I S H F .leaf x (.leaf D n) (stay A) (x n)
  | node {X Y Z : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
      [Fintype Z] [Nonempty Z] {A : Env X} {B : Env Y} {C : Env Z}
      {x : β → X → Vec ι} {l k : Tree β δ} {J : Sector} {m : δ} {g : Plan} {a : ℝ}
      {p : Path A B} {q : Path B C} {v : Y → Vec ι} {w : Z → Vec ι}
      {r s : Design}
      (left : Layout I S H F r x l p v) (right : Layout I S H F s (throughPath p x) k q w)
      (plan : Ready g I J a S H) (size : ∀ z, Bound a (raw q (F m) v w z)) :
      Layout I S H F (.node g a r s) x (.node J m l k) (attachNode p q g J (F m) v w H) output

variable {t : Tree β δ} {F : δ → Law ι} {x : β → X → Vec ι} {v : Y → Vec ι}
    {r : Design}

theorem mark (h : Form I S H F x t p v) : ∃ r, Layout I S H F r x t p v := by
  induction h with
  | leaf => exact ⟨_,.leaf ..⟩
  | node _ _ plan size il ir =>
    obtain ⟨r,hr⟩ := il
    obtain ⟨s,hs⟩ := ir
    exact ⟨_,.node hr hs plan size⟩

theorem erase (h : Layout I S H F r x t p v) : Form I S H F x t p v := by
  induction h with
  | leaf => exact .leaf ..
  | node _ _ plan size il ir => exact .node il ir plan size

end
end Erdos366.BaseChange
