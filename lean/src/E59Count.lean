import L211Newton

namespace Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Counts at the individual letters of one word. -/
def hist {A : Type} {k : ℕ} (word : Fin k → A) (x : A) : Fin (k+1) :=
  ⟨(Finset.univ.filter fun j => word j = x).card, Nat.lt_succ_of_le
    ((Finset.card_filter_le _ _).trans_eq (by simp))⟩

/-- Tilt a single letter, summing the resulting products over all words. -/
theorem all_words {A : Type} [Fintype A] (k : ℕ) (x : A) (b : ℝ) :
    (∑ w : Fin k → A, (1+b) ^ (hist w x).val) = (Fintype.card A + b) ^ k := by
  let f (y : A) : ℝ := if y = x then 1+b else 1
  have hf : ∑ y, f y = Fintype.card A + b := by
    have he (y : A) : f y = 1 + (if y = x then b else 0) := by
      by_cases h : y = x <;> simp [f, h]
    simp [he, Finset.sum_add_distrib]
  have hw (w : Fin k → A) : (1+b) ^ (hist w x).val = ∏ i, f (w i) := by
    change (1+b) ^ (Finset.univ.filter fun i => w i = x).card =
      ∏ i, if w i = x then 1+b else 1
    rw [← Finset.prod_filter, Finset.prod_const]
  simp_rw [hw]
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => A) (fun _ => f), hf]
  simp

/-- A subset of one histogram class has at most the total tilted weight.
No lower bound on the number of occurrences of x is required. -/
theorem weighted_count {A : Type} [Fintype A] {k : ℕ}
    {words : Finset (Fin k → A)} {h : A → Fin (k+1)}
    (hh : ∀ w ∈ words, hist w = h) (x : A) {b : ℝ} (hb : 0 ≤ 1+b) :
    words.card * (1+b) ^ (h x).val ≤ (Fintype.card A + b) ^ k := by
  rw [← all_words k x b]
  have hc : (∑ w ∈ words, (1+b) ^ (hist w x).val) = words.card * (1+b) ^ (h x).val := by
    rw [Finset.sum_congr rfl (g := fun _ => (1+b) ^ (h x).val)
      (fun w hw => by rw [hh w hw]), Finset.sum_const, nsmul_eq_mul]
  rw [← hc]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => pow_nonneg hb _)

end
end Erdos366.Empirical
