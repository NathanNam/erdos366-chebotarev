import BP78Single

namespace Erdos366.CollisionGate
open Finset Erdos366.RingGate.Projection
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {V F : Type} [Field F] {b r : ℕ} [Fintype V]

theorem hit_pi {Y : Type} (x y : V → Y) :
    hit x y = ∏ v, hit (x v) (y v) := by
  by_cases e : x = y
  · subst y
    simp [hit]
  · obtain ⟨v,hv⟩ := Function.ne_iff.mp e
    rw [prod_eq_zero (mem_univ v) (show hit (x v) (y v) = 0 from ite_eq_right hv)]
    exact ite_eq_right e

def project (hr : r ≤ b) (g : V → Seed F b) (x : V → Fin b → F) :
    V → Fin r → F := fun v => readRow hr (g v) (x v)

variable [Fintype F]

theorem independence (hr : r ≤ b) (x y : V → Fin b → F) :
    (∑ g : V → Seed F b, hit (project hr g x) (project hr g y)) =
      ∏ v, ∑ m : Seed F b, hit (readRow hr m (x v)) (readRow hr m (y v)) := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun g _ => hit_pi _ _

theorem joint_count (hb : 0 < b) (hr : r ≤ b) {x y : V → Fin b → F}
    (h : ∀ v, x v ≠ y v) :
    (∑ g : V → Seed F b, hit (project hr g x) (project hr g y)) =
      Fintype.card (V → Seed F b) * ratio (Fintype.card F) b r ^ Fintype.card V := by
  rw [independence]
  have eq (v : V) := single_count hb hr (h v)
  simp only [eq,prod_const,card_univ,mul_pow,Fintype.card_fun,Nat.cast_pow]

theorem target_size (F V : Type) [Field F] [Fintype F] [Fintype V] (r : ℕ) :
    Fintype.card (V → Fin r → F) = Fintype.card F ^ (Fintype.card V*r) := by
  simp only [Fintype.card_fun,Fintype.card_fin, mul_comm (Fintype.card V) r,pow_mul]

theorem joint_bound (hb : 0 < b) (hr : r ≤ b) {x y : V → Fin b → F}
    (h : ∀ v, x v ≠ y v) :
    (Fintype.card (V → Fin r → F):ℝ) *
      (∑ g : V → Seed F b, hit (project hr g x) (project hr g y)) ≤
      Fintype.card (V → Seed F b) := by
  rw [joint_count hb hr h, target_size, Nat.cast_pow,mul_comm (Fintype.card V) r,
    pow_mul,mul_left_comm,← mul_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _)
    (pow_le_one₀ (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (ratio_nonneg Fintype.one_lt_card hb r))
      (savings Fintype.one_lt_card hb hr))

end
end Erdos366.CollisionGate
