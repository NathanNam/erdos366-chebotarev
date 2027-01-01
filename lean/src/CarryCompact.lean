import CarryPolar
import BreakRefine

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {G : Type} {H : Mesh}

/-- Record the binary samples and normalize the unused nonpositive half line. -/
abbrev Bits (K : Type) [Field K] [NumberField K] :=
  {s : Aut K → ℝ → Prop // grid.Step (bit s) ∧ ∀ g u, u ≤ 0 → ¬ s g u}

variable (K)
omit [IsGalois ℚ K] in
theorem finite_bits : Finite (Bits K) := by
  let f : Bits K → Aut K → Fin grid.N → Bool :=
    fun s g i => decide (s.val g (grid.z i.val))
  refine Finite.of_injective f ?_
  intro a b h
  apply Subtype.ext
  funext g t
  apply propext
  by_cases ht : 0 < t
  · have hv : bit a.val g t = bit b.val g t := by
      by_cases hm : t ∈ Set.Ico (grid.z 0) (grid.z grid.N)
      · obtain ⟨i,hi,hi'⟩ := find_interval grid.z hm.1 _ hm.2
        rw [a.property.1.on_cell g i hi t hi',b.property.1.on_cell g i hi t hi']
        have he : a.val g (grid.z i) ↔ b.val g (grid.z i) := by
          simpa only [f,decide_eq_decide] using congrFun (congrFun h g) (⟨i,hi⟩ : Fin grid.N)
        simp only [bit,he]
      · rw [a.property.1.off_grid g t ht hm,b.property.1.off_grid g t ht hm]
    by_cases ha : a.val g t <;> by_cases hb : b.val g t <;> simp [bit,ha,hb] at hv ⊢
  · exact iff_of_false (a.property.2 g t (le_of_not_gt ht)) (b.property.2 g t (le_of_not_gt ht))

theorem bounded_bits : ∃ W : ℝ, 0 ≤ W ∧ ∀ s : Bits K,
    grid.value (bit s.val) ≤ W * Module.finrank ℚ K := by
  let := finite_bits K
  let := Fintype.ofFinite (Bits K)
  let f : Bits K → ℝ := fun s => |grid.value (bit s.val)|
  have hp (s : Bits K) : 0 ≤ f s := abs_nonneg _
  have he : (1:ℝ) ≤ Module.finrank ℚ K := by
    have he' : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    exact_mod_cast he'
  have hs := sum_nonneg (s:=univ) (fun s _ => hp s)
  refine ⟨∑ s, f s, hs, fun s => ?_⟩
  exact (le_abs_self _).trans ((single_le_sum (f:=f) (fun i _ => hp i) (mem_univ s)).trans
    (le_mul_of_one_le_right hs he))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms finite_bits
#print axioms bounded_bits
