import CarryMesh
import CarryDecay
import CarryCompact
import BreakArch

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {G : Type} {H : Mesh}

variable {M : ℕ} {T : Slots K M} {P I : Type} [Fintype I]
  {X : ℕ → ℝ} {D : ℕ → Mesh}

omit [IsGalois ℚ K] in
theorem bits_combined (T : Slots K M) (d : P → I → Option (Pulse M)) (s : Prof K)
    (r : ℕ) (X : ℝ) (i : P) :
    combined r s (counts (T.bits d X) i) =
      copies r • s + ∑ j, T.fill (d i j) X := by
  funext g u
  simp only [combined,counts,T.indicator_bits,Pi.add_apply,Pi.smul_apply,
    Finset.sum_apply]
  simp only [nsmul_eq_mul,Nat.cast_id]

theorem three_limits (h : NullPairs T) (hx : Tendsto X atTop atTop)
    (hX : ∀ n, 192 ≤ X n) (h0 : ∀ n, (D n).z 0 = 1) (h1 : ∀ n, (D n).z (D n).N = X n)
    (d : P → I → Option (Pulse M)) (s : P → Bits K)
    (ha : ∀ n i j, (D n).Step (indicator (T.bits d (X n)) i j))
    (hs : ∀ n i, (D n).Step (bit (s i).val)) (r : ℕ) :
    (∀ i, Tendsto (fun n => (D n).value (bit (s i).val)) atTop
      (𝓝 (grid.value (bit (s i).val)))) ∧
    (∀ i j, Tendsto (fun n => (D n).value (indicator (T.bits d (X n)) i j)) atTop (𝓝 0)) ∧
    (∀ i, Tendsto (fun n => (D n).value (combined r (bit (s i).val)
      (counts (T.bits d (X n)) i))) atTop (𝓝 ((copies r:ℝ)^2 * grid.value (bit (s i).val)))) := by
  have hv (n : ℕ) (i : P) : (D n).value (bit (s i).val) = grid.value (bit (s i).val) :=
    mesh_value (hs n i) (s i).property.1 (by rw [h0]; norm_num [grid])
  have ht (i : P) : Tendsto (fun n => (D n).value (bit (s i).val)) atTop
      (𝓝 (grid.value (bit (s i).val))) := by
    simp only [hv]; exact tendsto_const_nhds
  simp only [T.indicator_bits] at ha
  refine ⟨ht,?_,?_⟩
  · intro i j
    simp only [T.indicator_bits]
    exact self_fill h hx hX h0 h1 (d i j) (fun n => ha n i j)
  · intro i
    simp only [bits_combined]
    exact join_limit h hx hX h0 h1 (d i) (fun n => ha n i) (s i).val
      (s i).property.1 (fun n => hs n i) (ht i) (copies r)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms bits_combined
#print axioms three_limits
