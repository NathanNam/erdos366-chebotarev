import LevelSum

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

variable (T : Slots K M) (C : Clock K n) {r k : ℕ} {X : ℝ}
  (hc : 2*n ≤ copies r) (g : Aut K) (u : Freq) (b : ℕ) (hb : 0 < b)

def reachedAt (b v : ℕ) : ℤ := if b ≤ v then 1 else 0

include hb in
theorem first_exchange (h : Aut K) {H : ℕ} (hH : H ≤ n/2) :
    let B := batch T (Clock.first n H hH h) hc 1
    (∑ s, reachedAt b (B.delivered s g u.val)) =
    (∑ i : Fin (n+1), reachedAt b
      (if g = h then (traceSpec u).clip n 0 H i else (traceSpec u).base n)) +
      ∑ v, reachedAt b (B.displaced v g u.val) := by
  have e := balance T (Clock.first n H hH h) hc 1 (reachedAt b) g u
    (by simp [reachedAt,hb.ne'])
  dsimp only
  rw [e]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases hh : g = h <;> simp [Clock.state,Clock.first,Window.row,hh,Spec.start]

include hb in
theorem final_levels (he : Even n) (hj : 0 < j) :
    let B := batch T (Clock.all K n j) hc j
    (∑ s, reachedAt b (B.delivered s g u.val)) =
    (∑ i : Fin (n+1), reachedAt b
      (Global366.Orders.order n (orderAt (1/u.val)) (Trace.cut 192 u.val).toNat i.val)) +
      ∑ v, reachedAt b (B.displaced v g u.val) := by
  have e := balance T (Clock.all K n j) hc j (reachedAt b) g u (by simp [reachedAt,hb.ne'])
  rw [Clock.endpoint hj he] at e
  exact e

theorem packet_balance (j : ℕ) (hk : 0 < k) (hX : 192 ≤ X)
    (F : ℕ → ℤ) (hz : F 0 = 0) :
    let B := batch T C hc j
    (∑ p, F ((B.sheet hk).sourceOrders X p g u.val)) =
    (∑ i, F (C.state g j u i)) + ∑ a, F (B.scalar k X a g u.val) := by
  have hh := (batch T C hc j).transaction hk hX F g u.val
  rw [((batch T C hc j).sheet hk).count,balance T C hc j F g u hz] at hh
  dsimp only
  linarith only [hh]

include hb in
theorem packet_levels (he : Even n) (hj : 0 < j) (hk : 0 < k) (hX : 192 ≤ X) :
    let B := batch T (Clock.all K n j) hc j
    (∑ p, reachedAt b ((B.sheet hk).sourceOrders X p g u.val)) =
    ∑ s, reachedAt b (finalOrders (B.scalar k X) n g u.val s) := by
  have e := packet_balance T (Clock.all K n j) hc g u j hk hX (reachedAt b)
    (by simp [reachedAt,hb.ne'])
  rw [Clock.endpoint hj he] at e
  dsimp only
  exact e.trans (Fintype.sum_sum_type (fun s => reachedAt b (finalOrders
    ((batch T (Clock.all K n j) hc j).scalar k X) n g u.val s))).symm

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms first_exchange
#print axioms final_levels
#print axioms packet_balance
#print axioms packet_levels
