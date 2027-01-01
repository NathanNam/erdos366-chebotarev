import AQ76Pull
import AQ76Bound

namespace Erdos366.CascadeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {A : Env X} {I B C D J K : Sector} {p q : Plan} {H S s Y Z : ℝ}
variable {F M : Law ι} {x y z : X → Vec ι}

def product (F : Law ι) (x y : X → Vec ι) := fun a => F (x a) (y a)

def feed (p : Plan) (M : Law ι) (z : X → Vec ι) :=
  fun w : Stage p X ι => M (output w) (z (previous p X ι w))

omit [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι] in
theorem product_typed (F : Law ι) (l : B ≤ I) (r : C ≤ I)
    (tx : A.Typed B x) (ty : A.Typed C y) : A.Typed I (product F x y) := by
  intro a b h
  exact congrArg₂ (fun u v => F u v) (tx.mono l h) (ty.mono r h)

omit [Fintype X] [Nonempty X] in
theorem carry_typed (p : Plan) (J : Sector) (tz : A.Typed D z) :
    (env p A J ι).Typed D (fun a => z (previous p X ι a)) := by
  intro a b h
  exact tz (project p A J ι h)

omit [Fintype X] [Nonempty X] in
theorem feed_typed (M : Law ι) (hp : Ready p I J Y S H)
    (d : D ≤ I) (tz : A.Typed D z) :
    (env p A J ι).Typed I (feed p M z) :=
  product_typed M (retained hp) d (output_type A p.mid p.drop₁ J p.drop₂ ι p.r p.q)
    (carry_typed p J tz)

omit [Fintype X] [Nonempty X] in
theorem feed_bound {c t : ℝ} (hp : Ready p I J Y S H)
    (hM : ∀ j, rowMass M j ≤ Real.exp c) (hz : ∀ a, Bound t (z a))
    (w : Stage p X ι) : Bound (Y+2*S+t+c) (feed p M z w) :=
  grow hM (Nested.size hp.2.2.2.2.1 w) (hz _)

end
end Erdos366.CascadeGate
