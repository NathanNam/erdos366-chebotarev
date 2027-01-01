import N57Insert
import Mathlib.Tactic.Linarith
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {δ M : ℝ} {a b : ℂ}

theorem convex_norm (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    ‖(1 - (δ : ℂ)) * a + (δ : ℂ) * b‖ ≤ (1-δ) * A + δ * B := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr h1),Real.norm_of_nonneg h0]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h1))
    (mul_le_mul_of_nonneg_left hb h0)

theorem convex_error (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {c : ℂ} {n : ℕ}
    (ha : ‖a-c‖ ≤ 2*M*(1-(1-δ)^n)) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) :
    ‖(1 - (δ : ℂ)) * a + (δ : ℂ) * b - c‖ ≤ 2*M*(1-(1-δ)^(n+1)) := by
  rw [show (1 - (δ : ℂ))*a + (δ : ℂ)*b - c =
    (1 - (δ : ℂ))*(a-c) + (δ : ℂ)*(b-c) by ring]
  refine (convex_norm h0 h1 ha ((norm_sub_le _ _).trans (add_le_add hb hc))).trans ?_
  rw [pow_succ]
  exact le_of_eq (by ring)

variable {α : Type} [Fintype α] {v : α → ℂ} {δ : ℝ}
variable {ι : Type} [DecidableEq ι] [Fintype ι] {i : ι} {s : Finset ι}
variable {F : (ι → ℂ) → ℂ} {x : ι → ℂ}

omit [Fintype ι] in
theorem update_fourth (a : ι → Fin 4) (j : Fin 4) :
    Function.update (fourth ∘ a) i (fourth j) = fourth ∘ Function.update a i j := by
  funext l
  by_cases h : l = i
  · subst l; simp
  simp [h]

theorem part_bound [Nonempty α] (hv : Moments v δ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hf : Separate F) (hm : ∀ a : ι → Fin 4, ‖F (fourth ∘ a)‖ ≤ M)
    (s : Finset ι) (a : ι → Fin 4) : ‖part s v F (fourth ∘ a)‖ ≤ M := by
  induction s using Finset.induction_on generalizing a with
  | empty => rw [part_empty]; exact hm a
  | @insert i s hi ih =>
    have h (j : Fin 4) : ‖part s v F (Function.update (fourth ∘ a) i (fourth j))‖ ≤ M := by
      rw [update_fourth]; exact ih _
    rw [step_match hi hf hv]
    refine (convex_norm h0 h1 (mean_norm_le _ h) (h 0)).trans ?_
    exact le_of_eq (by ring)

end
end Erdos366.Noise
