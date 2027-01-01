import LevelDirectSum

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j : ℕ}

theorem aligned_goals (he : Even n) (p q : Spec) :
    (∑ i : Fin (n+1), (p.goal n i : ℝ) * q.goal n i) =
    (n+1 : ℝ) * (p.base n : ℝ) * q.base n + Global366.Orders.J n / 2 * p.a * q.a := by
  simp only [Spec.goal,Global366.Orders.order_cast he (p.ha.trans p.hb),
    Global366.Orders.order_cast he (q.ha.trans q.hb)]
  rw [Fin.sum_univ_eq_sum_range
      (fun i => Global366.Orders.q n p.a p.t i * Global366.Orders.q n q.a q.t i) (n+1),
    Global366.Orders.aligned,Spec.base,Spec.base,Nat.cast_mul,Nat.cast_mul]
  ring

/-- At a fixed automorphism the row products telescope without any
clipping error, including when the two frequencies coincide. -/
theorem direct_product (T : Slots K M) (he : Even n) (hj : 0 < j)
    (g : Aut K) (u v : Freq) :
    (∑ i, ((fixedBatch T n j).delivered i g u.val : ℝ) *
      (fixedBatch T n j).delivered i g v.val) -
    (∑ w, ((fixedBatch T n j).displaced w g u.val : ℝ) *
      (fixedBatch T n j).displaced w g v.val) =
    (n+1 : ℝ) * ((traceSpec u).base n : ℝ) * (traceSpec v).base n +
      Global366.Orders.J n / 2 * (traceSpec u).a * (traceSpec v).a := by
  have h := Direct.balance T (Clock.all K n j) (dyad_bounds (2*n)).2.1 j
    (fun x y => (x:ℝ)*y) g u v (by simp)
  rw [Clock.endpoint hj he g u,Clock.endpoint hj he g v] at h
  exact h.trans (aligned_goals he (traceSpec u) (traceSpec v))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms aligned_goals
#print axioms direct_product
