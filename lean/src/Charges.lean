import Mask

namespace Erdos366.CarryCut
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor Erdos366.Carry Finset
open scoped Classical

theorem alphabet_bound {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (f : X → Y) : entropy f ≤ Real.log (Fintype.card Y) := by
  have hY : 0 < (Fintype.card Y : ℝ) := by positivity
  have hX : (Fintype.card X : ℝ) ≠ 0 := by positivity
  apply le_trans (entropy_le f (fun _ => Real.log (Fintype.card Y)) ?_)
  · simp only [mean,sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (mul_div_cancel_left₀ _ hX)
  · simp only [Real.exp_neg,Real.exp_log hY,sum_const,nsmul_eq_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_one hY).mpr (Nat.cast_le.mpr (card_le_univ _))

variable {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {r : ℕ} {L : PriceModel}

def discarded (w : X × Fresh ι r) : ι → ZMod (modulus r) := w.2.2

theorem discard_cost {K : Sector} {A : Env (X × Fresh ι r)} {b : Body L (X × Fresh ι r)}
    (hb : b.Sep) (hz : A.Typed K discarded) (h0 : b + Body.tap L 0 discarded ≤ b)
    (P : Plane) {B : ℝ} (hw : K.w ({0} ∪ {P}) - K.w {0} ≤ B) :
    0 ≤ (b + Body.tap L P discarded).cost A - b.cost A ∧
    (b + Body.tap L P discarded).cost A - b.cost A ≤
      (Fintype.card ι : ℝ) * Real.log (modulus r) * B := by
  have hh : b + Body.taps L {0} discarded ≤ b := by rw [Body.taps_singleton]; exact h0
  obtain ⟨hlo,hhi⟩ := entropy_taps _ hb hz (singleton_nonempty _) hh {P}
  rw [Body.taps_singleton] at hlo hhi
  have hi : entropy (discarded (X := X) (ι := ι) (r := r)) ≤
      (Fintype.card ι : ℝ) * Real.log (modulus r) := by
    simpa only [Fintype.card_fun,ZMod.card,Nat.cast_pow,Real.log_pow] using
      alphabet_bound (discarded (X := X) (ι := ι) (r := r))
  have hn : 0 ≤ K.w ({0} ∪ {P}) - K.w {0} :=
    sub_nonneg.mpr (K.w_mono (singleton_nonempty _) subset_union_left)
  have hm : (1:ℝ) ≤ modulus r := by unfold modulus; push_cast; linarith [(Nat.cast_nonneg (α := ℝ) r)]
  refine ⟨hlo,hhi.trans ?_⟩
  rw [mul_comm _ B]
  exact (mul_le_mul_of_nonneg_left hi hn).trans
    (mul_le_mul_of_nonneg_right hw (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hm)))

omit [Nonempty X] [Fintype X] in
theorem retain {b f : Body L X} (h : b + f ≤ b) (g : Body L X) : b + g + f ≤ b + g := by
  rw [add_right_comm]
  exact add_le_add h le_rfl

end
end Erdos366.CarryCut
