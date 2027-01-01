import UnfoldLabelDef

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace Reflection

/-- Reindex the upper triangle by displacement and its lower index. -/
theorem triangle_reindex (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, if i.val ≤ j.val then f (j.val-i.val) i.val else 0) =
      ∑ r ∈ range N, ∑ i ∈ range (N-r), f r i := by
  have h (i : ℕ) :
      (∑ j : Fin N, if i ≤ j.val then f (j.val-i) i else 0) =
        ∑ r ∈ range N, if r+i < N then f r i else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if i ≤ j then f (j-i) i else 0),
      ← sum_filter, ← sum_filter]
    refine sum_nbij' (fun j => j-i) (fun r => r+i) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_filter,mem_range]
      intros
      omega
    · simp only [mem_filter,mem_range]
      intros
      omega
    · simp only [mem_filter,mem_range]
      intros
      omega
    · exact fun _ _ => Nat.add_sub_cancel _ _
    · exact fun _ _ => rfl
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ r ∈ range N, if r+i < N then f r i else 0),
    sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_filter]
  have e : (range N).filter (fun i => r + i < N) = range (N-r) := by
    ext
    simp only [mem_filter,mem_range]
    omega
  rw [e]

/-- Split the square sum into two copies of the same triangle.
The diagonal input already includes both orientations. -/
theorem half_reindex (N : ℕ) (a : Fin N → Fin N → ℝ) (f : ℕ → ℕ → ℝ)
    (hs : ∀ i j, j < i → a i j = a j i)
    (hu : ∀ i j, i < j → a i j = f (j.val-i.val) i.val)
    (hd : ∀ i, a i i = f 0 i.val + f 0 i.val) :
    (∑ i, ∑ j, a i j) / 2 =
      ∑ r ∈ range N, ∑ i ∈ range (N-r), f r i := by
  let b (i j : Fin N) := if i.val ≤ j.val then f (j.val-i.val) i.val else 0
  have h : ∀ i j, a i j = b i j + b j i := by
    intro i j
    rcases lt_trichotomy i j with hij|rfl|hji
    · rw [hu i j hij]
      simp only [b,ite_eq_left (show i.val ≤ j.val from hij.le),
        ite_eq_right (show ¬ j.val ≤ i.val from not_le.mpr hij),add_zero]
    · simp only [b,le_refl,ite_true,Nat.sub_self,hd]
    · rw [hs i j hji,hu j i hji]
      simp only [b,ite_eq_left (show j.val ≤ i.val from hji.le),
        ite_eq_right (show ¬ i.val ≤ j.val from not_le.mpr hji),zero_add]
  rw [← triangle_reindex N f]
  change _ = ∑ i, ∑ j, b i j
  simp_rw [h,sum_add_distrib]
  rw [sum_comm (f := fun i j => b j i)]
  ring

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.triangle_reindex
#print axioms Reflection.half_reindex
