import ProgTableSum
import ProgTableDiag

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh} {X Y : Profile ℕ}

/-- Either orientation is integrable separately, prior to any cancellation. -/
theorem oriented_int (hm : M.Prime) (hx : TableStep M D X) (hy : TableStep M D Y) :
    IntegrableOn (fun v => oriented M D X Y v / v^2) (Set.Ico (1:ℝ) (D.z D.N)) := by
  let I := Set.Ico (1:ℝ) (D.z D.N)
  have hg (p : Nat.Primes) (r : ℕ) (_ : r ∈ range D.M) :
      IntegrableOn (fun v => upShift M X Y p r v / v^2) I :=
    (upShift_int hm hx hy p r).mono_set (fun _ hv => zero_lt_one.trans_le hv.1)
  have hp (p : Nat.Primes) (_ : p ∈ contributing M D) :
      IntegrableOn (fun v => Real.log p.val * ∑ r ∈ range D.M, upShift M X Y p r v / v^2) I :=
    (integrable_finsetSum _ (hg p)).const_mul _
  refine (integrable_finsetSum _ hp).congr ?_
  filter_upwards with v
  simp only [← sum_div, ← mul_div_assoc, upShift_sum hm]

theorem table_formula_integrable (hm : M.Prime) (hx : TableStep M D X) (hy : TableStep M D Y) :
    IntegrableOn (fun v => (oriented M D X Y v + oriented M D Y X v - diagonal M X Y v) / v^2)
      (Set.Ico (1:ℝ) (D.z D.N)) := by
  simp only [sub_div,add_div]
  exact ((oriented_int hm hx hy).add (oriented_int hm hy hx)).sub (diagonal_int hx hy)

/-- The positive powers contribute two orientations. The zero shift contributes
the negative covariance exactly once at the exceptional prime. -/
theorem table_formula (hm : M.Prime) (h : D.z 0 = 1) (hx : TableStep M D X)
    (hy : TableStep M D Y) :
    tableContact M D X Y = ∫ v in Set.Ico (1:ℝ) (D.z D.N),
      (oriented M D X Y v + oriented M D Y X v - diagonal M X Y v) / v^2 := by
  obtain ⟨hi,he⟩ := pairShift_total hm h hx hy
  simp only [tableContact,sum_range_succ',mul_add,sum_add_distrib,sub_div]
  rw [he,slice_zero_total hm h,integral_sub hi (diagonal_int hx hy),sub_eq_add_neg]

#check table_formula

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms oriented_int
#print axioms table_formula_integrable
#print axioms table_formula
