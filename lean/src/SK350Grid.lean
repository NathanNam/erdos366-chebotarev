import SK348Metric

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
set_option maxHeartbeats 950000

/-- One forbidden value on the coordinate assigned to each test. -/
theorem grid350 [Nonempty B] (h : Fintype.card J < Fintype.card B)
    (r : J → I) (bad : J → (I → B) → Prop)
    (unique : ∀ j x y, bad j x → bad j y → (∀ i, i ≠ r j → x i = y i) → x = y) :
    ∃ x, ∀ j, ¬ bad j x := by
  by_contra! hf
  choose j hj using hf
  let f := fun v : (I → B) × B => (j v.1,Function.update v.1 (r (j v.1)) v.2)
  have hi : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ he
    obtain ⟨e,ee⟩ := Prod.mk.inj he
    change j x = j y at e
    change Function.update x (r (j x)) a = Function.update y (r (j y)) b at ee
    rw [← e] at ee
    have hab : a = b := by simpa using congrFun ee (r (j x))
    have hx := unique (j x) x y (hj x) (e.symm ▸ hj y) (by
      intro i hi
      simpa only [Function.update_of_ne hi] using congrFun ee i)
    exact Prod.ext hx hab
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod,Fintype.card_prod,Nat.mul_comm (Fintype.card J)] at hc
  exact (Nat.mul_lt_mul_of_pos_left h Fintype.card_pos).not_ge hc

theorem apart350 {a b : ℕ} (h : a ≠ b) (z : ℂ) :
    2 * ‖z‖ ≤ ‖((2:ℂ)*a - 2*b)*z‖ := by
  rw [← mul_sub,norm_mul,norm_mul,Complex.norm_ofNat]
  have h₁ : 1 ≤ ‖(a:ℂ) - b‖ := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rcases lt_or_gt_of_ne h with he|he
    · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr he))]
      have ht : (a:ℝ)+1 ≤ b := by exact_mod_cast he
      linarith
    · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr he))]
      have ht : (b:ℝ)+1 ≤ a := by exact_mod_cast he
      linarith
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) h₁) (norm_nonneg _)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.grid350
#print axioms Erdos366.Skeleton.Neutral.apart350
