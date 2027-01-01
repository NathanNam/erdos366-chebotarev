import N57Base
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {α : Type} [Fintype α] {v : α → ℂ} {δ : ℝ}

theorem mean_add (f g : α → ℂ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  rw [mean,Finset.sum_add_distrib,mul_add]; rfl

theorem mean_sub (f g : α → ℂ) :
    mean (fun a => f a - g a) = mean f - mean g := by
  rw [mean,Finset.sum_sub_distrib,mul_sub]; rfl

theorem mean_scale (c : ℂ) (f : α → ℂ) :
    mean (fun a => c * f a) = c * mean f := by
  rw [mean,← Finset.mul_sum,mul_left_comm]; rfl

theorem mean_star (f : α → ℂ) :
    mean (fun a => star (f a)) = star (mean f) := by
  simp [mean]

theorem mean_swap {β : Type} [Fintype β] (f : α → β → ℂ) :
    mean (fun a => mean (f a)) = mean (fun b => mean (fun a => f a b)) := by
  unfold mean
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm,mul_left_comm]

variable [Nonempty α]

theorem mean_const (c : ℂ) : mean (fun _ : α => c) = c := by
  have hn : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [mean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hn]

theorem mean_norm_le (f : α → ℂ) {M : ℝ} (hf : ∀ a, ‖f a‖ ≤ M) :
    ‖mean f‖ ≤ M := by
  have hn : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mean,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hn]
  refine (norm_sum_le _ _).trans ?_
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hf a)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h

def fourth (i : Fin 4) : ℂ := ![1, Complex.I, -1, -Complex.I] i

theorem fourth_zero : fourth 0 = 1 := rfl

theorem fourth_moments : Moments fourth 0 := by
  constructor
  · intro i
    fin_cases i <;> simp [fourth]
  · simp [mean, Fin.sum_univ_four, fourth]
  · simp [mean, Fin.sum_univ_four, fourth]

end
end Erdos366.Noise
