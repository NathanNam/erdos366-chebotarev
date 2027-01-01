import BP78Product

namespace Erdos366.CollisionGate
open Erdos366.RingGate.Projection
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {V F X : Type} [Field F] {b r : ℕ} [Fintype V] [Fintype F] [Fintype X] [Nonempty X]

def distinctAt (z : X → V → Fin b → F) :=
  ∀ x y, x ≠ y → ∀ v, z x v ≠ z y v

theorem good_seed (hb : 0 < b) (hr : r ≤ b) (z : X → V → Fin b → F) (h : distinctAt z) :
    ∃ g : V → Seed F b, (misses (fun x => project hr g (z x)) : ℝ) * Fintype.card X ≤
      Fintype.card (V → Fin r → F) * ((Fintype.card (V → Fin r → F):ℝ)-1) := by
  exact few_misses (fun g x => project hr g (z x)) (fun x y hxy => joint_bound hb hr (h x y hxy))

/-- The exact frequency statement and the single simultaneous choice. -/
theorem projection_law (hb : 0 < b) (hr : r ≤ b) (z : X → V → Fin b → F)
    (h : distinctAt z) :
    let D := (Fintype.card F:ℝ)^(Fintype.card V*r)
    (∀ x y, x ≠ y →
      (∑ g : V → Seed F b, hit (project hr g (z x)) (project hr g (z y))) /
        (Fintype.card (V → Seed F b) : ℝ) =
        ratio (Fintype.card F) b r ^ Fintype.card V) ∧
    D * ratio (Fintype.card F) b r ^ Fintype.card V ≤ 1 ∧
    ∃ g : V → Seed F b, (misses (fun x => project hr g (z x)) : ℝ) * Fintype.card X ≤
      D * (D-1) := by
  intro D
  refine ⟨fun x y hxy => ?_,?_,?_⟩
  · have q : (0:ℝ) < Fintype.card (V → Seed F b) := by exact_mod_cast Fintype.card_pos
    rw [joint_count hb hr (h x y hxy),mul_div_cancel_left₀ _ q.ne']
  · unfold D
    rw [mul_comm (Fintype.card V),pow_mul,← mul_pow]
    exact pow_le_one₀ (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (ratio_nonneg Fintype.one_lt_card hb r)) (savings Fintype.one_lt_card hb hr)
  · have w := good_seed hb hr z h
    rw [target_size,Nat.cast_pow] at w
    exact w

end
end Erdos366.CollisionGate
