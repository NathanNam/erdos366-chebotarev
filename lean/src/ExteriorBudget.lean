import ExteriorKernel

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {D : Mesh}
  {l m k cap : ℕ} {X : ℝ}

variable {B : ℝ}
def budget (M : ℕ) (D : Mesh) (B : ℝ) (l m : ℕ) :=
  192 * B * (width D l * far M D m + far M D l * width D m)

theorem budget_nn (M : ℕ) (hl : l < D.N) (hm : m < D.N) (hB : 0 ≤ B) :
    0 ≤ budget M D B l m :=
  mul_nonneg (by positivity) (add_nonneg (mul_nonneg (width_nn hl) (far_nn M hm))
    (mul_nonneg (far_nn M hl) (width_nn hm)))

theorem budget_cell (hl : l < D.N) (hm : m < D.N) (hM : 385 ≤ (M:ℝ))
    (hB : 0 ≤ B) (b : Bool) {z : ℝ} (hz : 0 ≤ z)
    (hs : z = 0 ∨ Apart M D l m ∧ z ≤ B) :
    coeff b D l m * z ≤ budget M D B l m := by
  rcases hs with h|⟨h,h'⟩
  · rw [h,mul_zero]; exact budget_nn M hl hm hB
  have hw := width_nn hl
  have hw' := width_nn hm
  refine (mul_le_mul (coeff_le hM hl hm h b) h' hz (by positivity)).trans ?_
  rw [show (192:ℝ) * width D l * width D m * B = 192 * B * (width D l * width D m) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 192*B)
  rcases h with h|h
  · have he : far M D m = width D m := ite_eq_left h.2
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg (far_nn M hl) hw')
  · have he : far M D l = width D l := ite_eq_left h.2
    rw [he]
    exact le_add_of_nonneg_left (mul_nonneg hw (far_nn M hm))

theorem total_budget (h : D.z 0 = 1) (hM : 385 ≤ (M:ℝ)) (hB : 0 ≤ B) :
    ∑ l ∈ range D.N, ∑ m ∈ range D.N, budget M D B l m ≤ 384 * B / ((M:ℝ)-1) := by
  have hn : 0 ≤ ∑ i ∈ range D.N, far M D i :=
    sum_nonneg fun _ hi => far_nn _ (mem_range.mp hi)
  have hp : 0 ≤ ∑ i ∈ range D.N, width D i :=
    sum_nonneg fun _ hi => width_nn (mem_range.mp hi)
  simp only [budget,←mul_sum,sum_add_distrib,←sum_mul]
  rw [show 384 * B / ((M:ℝ)-1) = 192 * B * (1 * (1/((M:ℝ)-1)) +
      (1/((M:ℝ)-1)) * 1) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (widths h) (fars hM) hn zero_le_one)
    (mul_le_mul (fars hM) (widths h) hp (one_div_nonneg.mpr (by linarith))))
      (by positivity)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms budget_cell
#print axioms total_budget
