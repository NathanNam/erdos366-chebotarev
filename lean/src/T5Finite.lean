import T5Extend
import T5Single
import T5Insert

namespace Erdos366.Prices.Tap
open Erdos366.Prices.Body Erdos366.Prices.Cone Erdos366.Prices.Mixing
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K X D : Type} [Field K] {v : AbsoluteValue K ℝ}

variable [Finite X] [Finite D]

theorem many_ge (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane X) (F : X → K) (f : X → D) (B : Finset Plane) :
    P.val L F ≤ many P L F f B := by
  induction B using Finset.induction_on with
  | empty => exact (many_empty hv P L F f).symm.le
  | @insert b B hb ih =>
    rw [many_insert hv P L F f B b hb]
    exact ih.trans (le_cost hv P _ _ _ _)

/-- The sharp bound at every finite truncation, also when that array is zero. -/
theorem many_le [Nonempty D] (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane X) (F : X → K) (f : X → D) {A : Finset Plane}
    (ha : A.Nonempty) (hr : Readable L F f A) (B : Finset Plane) :
    many P L F f B ≤ P.val L F +
      ↑((circleWidth (A ∪ B) - circleWidth A) * Real.log (Nat.card D)) := by
  induction B using Finset.induction_on with
  | empty => simp [many_empty hv P L F f]
  | @insert b B hb ih =>
    have hne : (A ∪ B).Nonempty := ha.mono Finset.subset_union_left
    have hs := one_site hv P (L.prod (sites B D)) (copies F f B) (fun z => f z.1)
      hne (readable_more hr B) b
    rw [many_insert hv P L F f B b hb, Finset.union_insert]
    refine hs.trans ((add_le_add ih le_rfl).trans ?_)
    rw [add_assoc, ← WithBot.coe_add, ← add_mul, add_comm (circleWidth _ - _),
      sub_add_sub_cancel]

end
end Erdos366.Prices.Tap
