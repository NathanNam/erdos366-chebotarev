import PivotActualField

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 2700
variable {K : Type} [Field K] [NumberField K] {M Z : ℕ} {X : ℝ}

open Census.Pivot Chain

theorem equivalent {I J : Type} [Fintype I] [Fintype J] (b : I → ℕ) (a : J → ℕ) (v : ℕ)
    (h : (∑ i, reachedAt v (b i)) = ∑ j, reachedAt v (a j)) :
    Nonempty (Active a v ≃ Active b v) := by
  have count {L : Type} [Fintype L] (f : L → ℕ) :
      (∑ i, reachedAt v (f i)) = (Fintype.card (Active f v):ℤ) := by
    unfold reachedAt Active
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Fintype.card_subtype]
  rw [count,count] at h
  exact ⟨Fintype.equivOfCardEq (Int.ofNat_injective h.symm)⟩

variable (T : Slots K M) (g : Aut K) {v : ℕ}

def outputs (X : ℝ) := finalOrders ((fixedBatch T 2 1).scalar 1 X) 2 g 2

theorem compact_match (hv : 0 < v) :
    Nonempty (Active (target T g) v ≃ Active (given T g) v) := by
  apply equivalent
  have hh := final_levels T (dyad_bounds (2*2)).2.1 g two v hv
    (show Even 2 from ⟨1,rfl⟩) (show 0 < 1 by decide)
  rw [Fintype.sum_sum_type (fun i => reachedAt v (target T g i))]
  exact hh

theorem packet_match (hX : 192 ≤ X) (hv : 0 < v) :
    Nonempty (Active (outputs T g X) v ≃ Active (inputs T g X) v) :=
  equivalent _ _ _ (fixed_levels T (show Even 2 from ⟨1,rfl⟩)
    (show 0 < 1 by decide) (show 0 < 1 by decide) hX g two hv)

theorem smallest :
    Populated T g 192 1 ∧
      Nonempty (Active (target T g) 1 ≃ Active (given T g) 1) ∧
      Nonempty (Active (outputs T g 192) 1 ≃ Active (inputs T g 192) 1) :=
  ⟨population T g le_rfl Nat.zero_lt_one (by decide),compact_match T g Nat.zero_lt_one,
    packet_match T g le_rfl Nat.zero_lt_one⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
#print axioms equivalent
#print axioms compact_match
#print axioms packet_match
#print axioms smallest
