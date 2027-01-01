import N57Swap
import N57Six
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {α : Type} [Fintype α] {v : α → ℂ} {δ : ℝ}
variable {ι : Type} [DecidableEq ι] [Fintype ι] {i : ι} {s : Finset ι}
variable {F : (ι → ℂ) → ℂ} {x : ι → ℂ}

omit [Fintype ι] in
theorem blend_pass (hi : i ∉ s) (x y : ι → ℂ) (z : ℂ) :
    blend s (Function.update x i z) y = Function.update (blend s x y) i z := by
  funext j
  by_cases h : j = i
  · subst j; simp [blend,hi]
  simp [blend,h]

omit [Fintype ι] [Fintype α] in
theorem blend_resample (hi : i ∉ s) (a : ι → α) (b : α) :
    blend (insert i s) x (v ∘ Function.update a i b) =
      blend s (Function.update x i (v b)) (v ∘ a) := by
  funext j
  by_cases h : j = i
  · subst j; simp [blend,hi]
  simp [blend,h]

theorem part_insert [Nonempty α] (hi : i ∉ s) :
    part (insert i s) v F x =
      mean (fun b => part s v F (Function.update x i (v b))) := by
  unfold part
  rw [resample i]
  simp only [blend_resample hi]

theorem step_match [Nonempty α] (hi : i ∉ s) (hf : Separate F) (hv : Moments v δ) :
    part (insert i s) v F x =
      (1 - (δ : ℂ)) * mean (fun j => part s v F (Function.update x i (fourth j))) +
        (δ : ℂ) * part s v F (Function.update x i 1) := by
  have he (a : ι → α) : mean (fun b => F (blend s (Function.update x i (v b)) (v ∘ a))) =
      (1 - (δ : ℂ)) * mean (fun j => F (blend s (Function.update x i (fourth j)) (v ∘ a))) +
        (δ : ℂ) * F (blend s (Function.update x i 1) (v ∘ a)) := by
    simp only [blend_pass hi]
    exact six_moments hv (hf i _)
  rw [part_insert hi]
  unfold part
  rw [mean_swap]
  simp only [he]
  rw [mean_add,mean_scale,mean_scale,mean_swap (α := ι → α) (β := Fin 4)]

end
end Erdos366.Noise
