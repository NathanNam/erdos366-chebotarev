import AR76Read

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

/-- Only the identity on a leaf and a literal pair of cuts after the two
child constructions are allowed. In particular the seed and read fields
are determined by the construction. -/
inductive Form {β δ ι : Type} [Fintype ι] [DecidableEq ι]
    (I : Sector) (S H : ℝ) (F : δ → Law ι) :
    ∀ {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
      {A : Env X} {B : Env Y}, (β → X → Vec ι) → Tree β δ → Path A B → (Y → Vec ι) → Prop where
  | leaf {X : Type} [Fintype X] [Nonempty X] {A : Env X}
      (x : β → X → Vec ι) (D : Sector) (n : β) :
      Form I S H F x (.leaf D n) (stay A) (x n)
  | node {X Y Z : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
      [Fintype Z] [Nonempty Z] {A : Env X} {B : Env Y} {C : Env Z}
      {x : β → X → Vec ι} {l k : Tree β δ} {J : Sector} {m : δ} {g : Plan} {a : ℝ}
      {p : Path A B} {q : Path B C} {v : Y → Vec ι} {w : Z → Vec ι}
      (left : Form I S H F x l p v) (right : Form I S H F (throughPath p x) k q w)
      (plan : Ready g I J a S H) (size : ∀ z, Bound a (raw q (F m) v w z)) :
      Form I S H F x (.node J m l k) (attachNode p q g J (F m) v w H) output

end
end Erdos366.QuotientTerm
