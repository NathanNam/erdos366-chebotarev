import SK142Result

/-! Upper comparison up to a vanishing one-sided error.
The compared sequences themselves need not converge or be bounded. -/
namespace Erdos366.Skeleton.Neutral
open Filter Erdos366.Skeleton.Calibration
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
def smallLE (f g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop, f G ≤ g G + ε

variable {f g h k : ℕ → ℝ}

theorem smallLE.of_le (a : ∀ᶠ i : ℕ in atTop, f i ≤ g i) : smallLE f g := by
  intro ε he
  exact a.mono fun i hi => hi.trans (le_add_of_nonneg_right he.le)

theorem smallLE.add (a : smallLE f g) (b : smallLE h k) :
    smallLE (fun i => f i + h i) (fun i => g i + k i) := by
  intro ε he
  filter_upwards [a (ε/2) (by positivity), b (ε/2) (by positivity)] with i m n
  linarith only [m,n]

theorem smallLE.scale (a : smallLE f g) {r : ℝ} (hr : 0 < r) :
    smallLE (fun i => r * f i) (fun i => r * g i) := by
  intro ε he
  filter_upwards [a (ε/r) (by positivity)] with i m
  simpa only [mul_add, mul_div_cancel₀ _ hr.ne'] using mul_le_mul_of_nonneg_left m hr.le

theorem smallLE.sum {ι : Type} (s : Finset ι) (a b : ι → ℕ → ℝ)
    (e : ∀ j ∈ s, smallLE (a j) (b j)) :
    smallLE (fun i => ∑ j ∈ s, a j i) (fun i => ∑ j ∈ s, b j i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply smallLE.of_le
    simp
  | @insert x s hn ih =>
    simp only [Finset.sum_insert hn]
    exact (e x (by simp)).add (ih (fun j hj => e j (Finset.mem_insert_of_mem hj)))

theorem prefix_const {G : ℕ} (hG : 0 < G) (a : ℝ) :
    prefixMean G (fun _ => a) = a := by
  unfold prefixMean
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem prefix_plus (G : ℕ) (f g : ℕ → ℝ) :
    prefixMean G (fun l => f l + g l) = prefixMean G f + prefixMean G g := by
  simp only [prefixMean, Finset.sum_add_distrib, add_div]

theorem prefix_minus (G : ℕ) (f g : ℕ → ℝ) :
    prefixMean G (fun l => f l - g l) = prefixMean G f - prefixMean G g := by
  simp only [prefixMean, Finset.sum_sub_distrib, sub_div]

theorem prefix_le_of_all {G : ℕ} {a b : ℕ → ℝ}
    (h : ∀ l, 1 ≤ l → l ≤ G^40 → a l ≤ b l) : prefixMean G a ≤ prefixMean G b := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun i _ => h _ (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt)

theorem prefix_sum {ι : Type} (G : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    prefixMean G (fun l => ∑ i ∈ s, f i l) = ∑ i ∈ s, prefixMean G (f i) := by
  unfold prefixMean
  rw [Finset.sum_comm,Finset.sum_div]

theorem prefix_smul (G : ℕ) (r : ℝ) (f : ℕ → ℝ) :
    prefixMean G (fun l => r * f l) = r * prefixMean G f := by
  unfold prefixMean
  rw [← Finset.mul_sum, mul_div_assoc]

end
end Erdos366.Skeleton.Neutral
