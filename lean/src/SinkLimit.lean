import SinkOutputs
import SinkCommon

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {k t : ℕ}

namespace Station
variable {cap : ℕ} (A : Station K M) (R : Request K cap)
    {X : ℕ → ℝ} {D : ℕ → Mesh} [IsGalois ℚ K]
    (h : NullPairs A.T) (hx : Tendsto X atTop atTop)
    (hX : ∀ l, 192 ≤ X l) (hd : ∀ l, A.Supports (D l) (X l))
include h hx hX hd

theorem row_limit (hk : 0 < k) (a : Line k) :
    Tendsto (fun l => (D l).value (A.rows R k a (X l))) atTop
      (𝓝 (grid.value (stack (A.layers R k a)))) := by
  simp only [A.shape R hk]
  exact stack_limit h hx hX (fun l => (hd l).start) (fun l => (hd l).stop)
    (A.leaves R k a) (fun l => A.list_step (hd l).waves _ _)
    (A.layers R k a) (fun l j => (hd l).compact _ (A.layers R k a j).property.1)

theorem total_limit (hk : 0 < k) :
    Tendsto (fun l => ∑ a : Line k, (D l).value (A.rows R k a (X l))) atTop
      (𝓝 (∑ a : Line k, grid.value (stack (A.layers R k a)))) :=
  tendsto_finsetSum univ (fun a _ => A.row_limit R h hx hX hd hk a)

omit h hx hX hd in
theorem cost_bound (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {M cap k : ℕ} (A : Station K M) (R : Request K cap),
      (∑ a : Line k, grid.value (stack (A.layers R k a))) ≤
        ((2:ℝ)*k+1)*B*((↑(cap/k):ℝ)+1)^2 := by
  obtain ⟨B,hB,hb⟩ := stack_bound K
  refine ⟨B,hB,?_⟩
  intro m c t S r
  refine (sum_le_sum (s:=univ) (fun (a : Line t) _ => hb (S.layers r t a))).trans ?_
  simp only [sum_const,card_univ,Line,Fintype.card_option,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  exact le_of_eq (by ring)
end Station

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.row_limit
#print axioms Station.total_limit
#print axioms Station.cost_bound
