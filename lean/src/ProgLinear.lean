import ProgBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh}

theorem avg_ext {x y : ℕ → ℝ} (he : ∀ a ∈ Ico 1 M, x a = y a) :
    avg M x = avg M y := by
  unfold avg
  rw [sum_congr rfl he]

theorem avg_minus (M : ℕ) (f g : ℕ → ℝ) :
    avg M (fun a => f a - g a) = avg M f - avg M g := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

theorem avg_plus (M : ℕ) (f g : ℕ → ℝ) :
    avg M (fun a => f a + g a) = avg M f + avg M g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

theorem avg_mul_right (M : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    avg M (fun a => f a * c) = avg M f * c := by
  rw [avg,avg,← sum_mul,div_mul_eq_mul_div]

theorem avg_mul_left (M : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg M (fun a => c * f a) = c * avg M f := by
  rw [avg,avg,← mul_sum,← mul_div_assoc]

theorem mesh_ext {f g : ℕ → ℝ} (he : ∀ q, 0 < q → f q = g q) :
    meshSum M D f = meshSum M D g := by
  unfold meshSum
  refine sum_congr rfl fun p _ => congrArg (Real.log p.val * ·) ?_
  exact sum_congr rfl fun _ _ => he _ (pow_pos p.prop.pos _)

theorem mesh_minus (M : ℕ) (D : Mesh) (f g : ℕ → ℝ) :
    meshSum M D (fun q => f q - g q) = meshSum M D f - meshSum M D g := by
  simp only [meshSum,sum_sub_distrib,mul_sub]

theorem mesh_plus (M : ℕ) (D : Mesh) (f g : ℕ → ℝ) :
    meshSum M D (fun q => f q + g q) = meshSum M D f + meshSum M D g := by
  simp only [meshSum,sum_add_distrib,mul_add]

theorem mesh_over (M : ℕ) (D : Mesh) (f : ℕ → ℝ) (c : ℝ) :
    meshSum M D (fun q => f q/c) = meshSum M D f/c := by
  simp only [meshSum,← sum_div,← mul_div_assoc]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms avg_ext
#print axioms avg_minus
#print axioms avg_plus
#print axioms avg_mul_right
#print axioms avg_mul_left
#print axioms mesh_ext
#print axioms mesh_minus
#print axioms mesh_plus
#print axioms mesh_over
