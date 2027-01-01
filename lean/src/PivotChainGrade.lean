import PivotChainSmall
import PivotGradeEvery

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census.Pivot
open Chain
variable {I J : Type} {k v : ℕ}

open LiftChain
set_option maxRecDepth 2900
set_option maxHeartbeats 5900000
variable (T : Slots K M)

def agrees (n j k : ℕ) :=
  ∀ (hk : 0 < k) (X : ℝ), 192 ≤ X → ∀ (g : Aut K) (u : Freq) (v : ℕ), 0 < v →
    let W := fixedBatch T n j
    Fintype.card (Active (fun i => (W.sheet hk).sourceOrders X i g u.val) v) =
      Fintype.card (Active (finalOrders (W.scalar k X) n g u.val) v)

theorem lift_of_agrees (h : agrees T n j k) : GradeLift T n j k := by
  intro hk X hX x y P
  let W := fixedBatch T n j
  have every (g : Aut K) (u : ℝ) (hu : 0 < u) :=
    Grade.every P.det P.unique (P.grades g u hu)
      (q:=fun i => (W.sheet hk).sourceOrders X i g u)
      (o:=finalOrders (W.scalar k X) n g u)
      (h hk X hX g ⟨u,hu⟩) (fun v _ => on_batch T hk hX g u v n j)
  refine ⟨⟨expand k P.old, Grade.order (Supply T n j) P.r k,
    Grade.order_inj P.r k, P.c, P.d, P.det,?_,?_⟩,rfl,rfl,rfl⟩
  · exact fun g u hu => (every g u hu).1
  · exact fun g u hu => (every g u hu).2

theorem smallest_grade : GradeLift T 2 1 1 := by
  apply lift_of_agrees
  intro hk X hX g u v hv W
  obtain ⟨f⟩ := Actual.equivalent _ _ _ (fixed_levels T (n:=2) (j:=1) (by decide)
    (by decide) hk hX g u hv)
  exact Fintype.card_congr f.symm

end Census.Pivot
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.Pivot.lift_of_agrees
#print axioms Census.Pivot.smallest_grade
