import N57Bound
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {α : Type} [Fintype α] {v : α → ℂ} {δ : ℝ}
variable {ι : Type} [DecidableEq ι] [Fintype ι] {i : ι} {s : Finset ι}
variable {F : (ι → ℂ) → ℂ} {x : ι → ℂ}

variable [Nonempty α] {M : ℝ}

theorem part_error (hv : Moments v δ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hf : Separate F) (hm : ∀ a : ι → Fin 4, ‖F (fourth ∘ a)‖ ≤ M)
    (s : Finset ι) (a : ι → Fin 4) :
    ‖part s v F (fourth ∘ a) - part s fourth F (fourth ∘ a)‖ ≤
      2*M*(1-(1-δ)^s.card) := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp [part_empty]
  | @insert i s hi ih =>
    have ref := part_bound fourth_moments le_rfl zero_le_one hf hm (insert i s) a
    rw [part_insert hi] at ref
    have err (j : Fin 4) :
        ‖part s v F (Function.update (fourth ∘ a) i (fourth j)) -
          part s fourth F (Function.update (fourth ∘ a) i (fourth j))‖ ≤
          2*M*(1-(1-δ)^s.card) := by
      rw [update_fourth]; exact ih _
    have atom : ‖part s v F (Function.update (fourth ∘ a) i 1)‖ ≤ M := by
      rw [← fourth_zero,update_fourth]
      exact part_bound hv h0 h1 hf hm _ _
    have h := mean_norm_le _ err
    rw [mean_sub] at h
    rw [step_match hi hf hv,part_insert (v := fourth) hi,Finset.card_insert_of_notMem hi]
    exact convex_error h0 h1 h atom ref

/-- Only a bound on the fixed fourth-root grid is required. -/
theorem product_error (hv : Moments v δ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hf : Separate F) (hm : ∀ a : ι → Fin 4, ‖F (fourth ∘ a)‖ ≤ M) :
    ‖prodMean v F - prodMean fourth F‖ ≤ 2*M*(1-(1-δ)^Fintype.card ι) := by
  simpa only [part_full,Finset.card_univ] using
    part_error hv h0 h1 hf hm Finset.univ (fun _ => 0)

theorem product_rate (hv : Moments v δ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hf : Separate F) (hm : ∀ a : ι → Fin 4, ‖F (fourth ∘ a)‖ ≤ M)
    {b : ℕ} (hb : δ ≤ 1 / (b : ℝ)^2) :
    ‖prodMean v F - prodMean fourth F‖ ≤ 2*M*Fintype.card ι / (b : ℝ)^2 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm (fun _ => 0))
  have he : 1 - (1-δ)^Fintype.card ι ≤ Fintype.card ι * δ := by
    have h := one_add_mul_le_pow (show -2 ≤ -δ by linarith) (Fintype.card ι)
    rw [sub_eq_add_neg 1 δ]
    linarith
  refine (product_error hv h0 h1 hf hm).trans ?_
  have hc := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  refine (mul_le_mul_of_nonneg_left (he.trans hc) (mul_nonneg zero_le_two hM)).trans ?_
  exact le_of_eq (by ring)

end
end Erdos366.Noise
