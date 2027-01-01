import PadSupplyInputs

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

def charge (D : Mesh) (X : ℝ) (i : P) :=
  (∑ l, D.value (indicator (E.matrix X) i l) / ((2:ℝ)^(depth r (tailDepth r) l))⁻¹)
    - D.value (E.sourceOrders X i)

theorem charge_formula (D : Mesh) (X : ℝ) (i : P) :
    E.charge D X i =
    (copies r:ℝ)*((copies r:ℝ)+1) * D.value (bit (E.s i).val) +
      (2:ℝ)^(r+tailDepth r) * (∑ j, D.value (indicator (T.bits E.d X) i j)) -
      D.value (combined r (bit (E.s i).val) (counts (T.bits E.d X) i)) := by
  unfold charge
  rw [← E.count,matrix,marked_count,Fintype.sum_sum_type]
  change ((∑ _ : Fin (copies r), D.value (bit (E.s i).val) / ((2:ℝ)^r)⁻¹) +
    (∑ j, D.value (indicator (T.bits E.d X) i j) / ((2:ℝ)^(r+tailDepth r))⁻¹)) - _ = _
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_inv_eq_mul,
    ← sum_mul,count_real]
  ring

variable {X : ℕ → ℝ} {D : ℕ → Mesh}
theorem charge_limit (h : NullPairs T) (hx : Tendsto X atTop atTop)
    (hX : ∀ l, 192 ≤ X l) (hS : ∀ l i, (E.station i).Supports (D l) (X l))
    (i : P) :
    Tendsto (fun l => E.charge (D l) (X l) i) atTop
      (𝓝 ((copies r:ℝ)*grid.value (bit (E.s i).val))) := by
  obtain ⟨h₁,h₂,h₃⟩ := three_limits h hx hX (fun l => (hS l i).start)
    (fun l => (hS l i).stop) E.d E.s
    (fun l u j => E.step (hS l) u (Sum.inr j))
    (fun l u => (hS l u).compact _ (E.s u).property.1) r
  have hh := tendsto_finsetSum univ (fun j _ => h₂ i j)
  have ht := (((h₁ i).const_mul ((copies r:ℝ)*((copies r:ℝ)+1))).add
    (hh.const_mul ((2:ℝ)^(r+tailDepth r)))).sub (h₃ i)
  simp only [sum_const_zero,mul_zero,add_zero] at ht
  rw [show (copies r:ℝ) * grid.value (bit (E.s i).val) =
    (copies r:ℝ) * ((copies r:ℝ)+1) * grid.value (bit (E.s i).val) -
      (copies r:ℝ)^2 * grid.value (bit (E.s i).val) by ring]
  exact ht.congr' (Eventually.of_forall fun l => (E.charge_formula (D l) (X l) i).symm)

end Sheet

end Station
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.Sheet.charge_formula
#print axioms Station.Sheet.charge_limit
