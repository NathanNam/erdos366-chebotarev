import I25Local
import I25Frac
import OAI.NumberTheory.Beal.Gauss.Extend

namespace Erdos366.Prices.Interp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A B ν X : Type} [Field A] [Field B] [Finite ν] [Finite X]
variable {a : Arena A B} {p : PriceAt B} {v : AbsoluteValue A ℝ}

open Erdos366.Prices.Laws

/-- A single lift works for all weights, finite formats and variables. -/
structure Lifted {A : Type} [Field A] {v : AbsoluteValue A ℝ} (Q : PlanePrice v) where
  field : Type
  [inst : Field field]
  arena : Arena A field
  lab : PriceAt field
  good : Good arena lab
  agree (x : A) : lab.av (arena.emb x) = v x
  const {X : Type} [Finite X] (L : Layout Plane X) (T : X → A) :
    lab.price.real L (arena.emb ∘ T) = Q.real L T

attribute [instance] Lifted.inst

theorem lift_dense [CharZero A] (Q : PlanePrice v)
    (hd : DenseRange (fun x : Aˣ => Real.log (v x))) : Nonempty (Lifted Q) := by
  obtain ⟨B,_,_,a,he⟩ := exists_extending A
  obtain ⟨g,hg⟩ := he v
  obtain ⟨p,hp,_,hv,h⟩ := hg v Q (fun _ => le_rfl) hd
  exact ⟨⟨B,a,p,hp,hv,h⟩⟩

theorem lift_local [CharZero A] [IsAlgClosed A] {u : FinPlace ℚ} {t : ℝ}
    (ht : 0 < t) (q : LocalPair A u t) : Nonempty (Lifted q.price) :=
  lift_dense q.price (local_dense ht q)

end
end Erdos366.Prices.Interp
