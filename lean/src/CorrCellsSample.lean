import CorrCellsIntegral

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace Corr
open BandArch

variable {M a : ℕ} {D : Mesh} {X : Profile ℕ}

theorem mem_reciprocal {i : ℕ} (hi : i < D.N) {t : ℝ} (ht : 0 < t) :
    t ∈ Set.Ioc (cellLeft D.z i) (cellRight D.z i) ↔
      1/t ∈ Set.Ico (D.z i) (D.z (i+1)) := by
  have hi₀ : 0 < D.z i := D.positive.trans_le (zle D hi.le)
  have hi₁ := hi₀.trans (zlt D hi)
  rw [Set.mem_Ioc, Set.mem_Ico, cellLeft, cellRight,div_lt_iff₀ hi₁,le_div_iff₀ hi₀,
    le_div_iff₀ ht,div_lt_iff₀ ht,mul_comm _ t,mul_comm (D.z (i+1)) t,and_comm]

theorem raw_prefix (hx : TableStep M D X) (ha : a ∈ Ico 1 M) {t : ℝ} (ht : 0 < t)
    (n : ℕ) (hn : n ≤ D.N) :
    (∑ i ∈ range n,
      intervalSample (cellLeft D.z i) (cellRight D.z i) (tableGrid D X a i) t) =
      if 1/t ∈ Set.Ico (D.z 0) (D.z n) then (X a (1/t) : ℝ) else 0 := by
  induction n with
  | zero => simp
  | succ i ih =>
    have ht' := zlt D hn
    have h₀ := zle D (show i ≤ D.N by omega)
    rw [sum_range_succ,ih (by omega),intervalSample]; simp only [Set.indicator,mem_reciprocal hn ht]
    by_cases hc : 1/t ∈ Set.Ico (D.z i) (D.z (i+1))
    · have he : 1/t ∈ Set.Ico (D.z 0) (D.z (i+1)) := ⟨h₀.trans hc.1,hc.2⟩
      have hne : 1/t ∉ Set.Ico (D.z 0) (D.z i) := fun h => hc.1.not_gt h.2
      rw [ite_eq_left hc,ite_eq_left he,ite_eq_right hne,zero_add,tableGrid]
      exact congrArg Nat.cast ((hx a ha).on_cell () i hn _ hc).symm
    · have he : 1/t ∈ Set.Ico (D.z 0) (D.z (i+1)) ↔ 1/t ∈ Set.Ico (D.z 0) (D.z i) := by
        constructor
        · exact fun h => ⟨h.1,lt_of_not_ge (fun h' => hc ⟨h',h.2⟩)⟩
        · exact fun h => ⟨h.1,h.2.trans ht'⟩
      rw [ite_eq_right hc,add_zero]; simp only [he]

theorem fn_table (hx : TableStep M D X) (ha : a ∈ Ico 1 M) {t : ℝ} (ht : 0 < t) :
    fn D (tableGrid D X a) t = (X a (1/t) : ℝ) := by
  unfold fn
  rw [raw_prefix hx ha ht D.N le_rfl]
  by_cases h : 1/t ∈ Set.Ico (D.z 0) (D.z D.N)
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    have hz : X a (1/t) = 0 := (hx a ha).off_grid () (1/t) (by positivity) h
    rw [hz,Nat.cast_zero]

theorem fn_zero (D : Mesh) (x : ℕ → ℝ) {t : ℝ} (ht : t ≤ 0) : fn D x t = 0 := by
  refine sum_eq_zero (fun i hi => ?_)
  apply Set.indicator_of_notMem
  exact fun h => ((BandArch.cell D (mem_range.mp hi)).1.trans h.1).not_ge ht

end Corr
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms mem_reciprocal
#print axioms raw_prefix
#print axioms fn_table
#print axioms fn_zero
