import SupplyTape

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K : Type} [Field K] [NumberField K] {M Z k t : ℕ} {X : ℝ}

namespace Station
variable (A : Station K M) (F : ℕ → ℤ)

theorem count_sort (a b : ℕ) :
    F a + F b = F (min a b) + F (max a b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,add_comm]

theorem sink_conservation {cap : ℕ} (B : Request K cap) (hk : 0 < k)
    (hX : 192 ≤ X) (g : Aut K) (u : ℝ) :
    F (A.state B k 0 X g u) + (∑ t : Fin (2*k), F (A.fresh B k t.val X g u)) =
    ∑ a : Line k, F (A.rows B k a X g u) := by
  have hs (m : ℕ) (hm : m ≤ 2*k) :
      F (A.state B k 0 X g u) + (∑ t ∈ range m, F (A.fresh B k t X g u)) =
      F (A.state B k m X g u) + ∑ t ∈ range m, F (A.emitted B k t X g u) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hc := count_sort F (A.state B k m X g u) (A.fresh B k m X g u)
      have he := A.compare_one B hk hX (show m < 2*k from hm) g u
      rw [he.1,he.2] at hc
      rw [sum_range_succ,sum_range_succ]
      have := ih (by omega)
      omega
  rw [Fintype.sum_option]
  have hu := hs (2*k) le_rfl
  rw [A.ends,← Fin.sum_univ_eq_sum_range (fun t => F (A.fresh B k t X g u)),
     ← Fin.sum_univ_eq_sum_range (fun t => F (A.emitted B k t X g u))] at hu
  simpa only [rows,Option.elim] using hu
end Station

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.sink_conservation
