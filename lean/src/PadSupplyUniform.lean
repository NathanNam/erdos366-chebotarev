import PadSupplyDispersion

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {K : Type} [Field K] [NumberField K] {M : ℕ}
namespace Station

variable {P : Type} {T : Slots K M} {r : ℕ} [IsGalois ℚ K]
namespace Sheet
variable (E : Sheet T P r)

def limit (i : P) := (copies r:ℝ)*grid.value (bit (E.s i).val)

theorem bound_uniform (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ {M r : ℕ} {T : Slots K M} {P : Type}
      (E : Sheet T P r) (i : P), |E.limit i| ≤ (copies r:ℝ)*W := by
  let := finite_bits K
  let := Fintype.ofFinite (Bits K)
  let f (s : Bits K) := |grid.value (bit s.val)|
  have hp (b : Bits K) (_ : b ∈ univ) : 0 ≤ f b := abs_nonneg _
  refine ⟨∑ b, f b,sum_nonneg hp,?_⟩
  intro _ r _ _ E i
  rw [limit,abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (single_le_sum hp (mem_univ (E.s i))) (Nat.cast_nonneg _)

theorem null_mask (i : P) (h : ∀ a g, ¬ E.mask i a g) : E.limit i = 0 := by
  have hz : bit (E.s i).val = 0 := by
    funext g u
    simp [s,coreBit,levels,core,h,bit]
  rw [limit,hz,val_zero,mul_zero]

variable {X : ℕ → ℝ} {D : ℕ → Mesh}

theorem total_charge [Fintype P] (h : NullPairs T) (hx : Tendsto X atTop atTop)
    (hX : ∀ l, 192 ≤ X l) (hS : ∀ l i, (E.station i).Supports (D l) (X l)) :
    Tendsto (fun l => ∑ i, E.charge (D l) (X l) i) atTop (𝓝 (∑ i, E.limit i)) :=
  tendsto_finsetSum univ (fun i _ => E.charge_limit h hx hX hS i)

theorem sparse [Fintype P] (J : Finset P) (h : ∀ i ∉ J, ∀ a g, ¬ E.mask i a g) :
    ∑ i, E.limit i = ∑ i ∈ J, E.limit i := by
  exact (sum_subset (subset_univ J) (fun i _ hi => E.null_mask i (h i hi))).symm

end Sheet

end Station
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.Sheet.bound_uniform
#print axioms Station.Sheet.null_mask
#print axioms Station.Sheet.total_charge
#print axioms Station.Sheet.sparse
