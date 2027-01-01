import BP78Survive

namespace Erdos366.CollisionGate
open Finset NumberField
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {E : Type} [Field E] [NumberField E] {b : ℕ}

def energy (x : Fin b → 𝓞 E) : ℝ := ∑ i, ∑ σ : E →+* ℂ, ‖σ (x i)‖ ^ 2

def boxCost (E : Type) [Field E] [NumberField E] (b p : ℕ) : ℝ :=
  b * ∑ σ : E →+* ℂ, (((p/2:ℕ):ℝ) * Erdos366.RingGate.mass σ)^2

def box (p : ℕ) (x : Fin b → 𝓞 E) :=
  ∀ i (σ : E →+* ℂ), ‖σ (x i)‖ ≤ ((p/2:ℕ):ℝ) * Erdos366.RingGate.mass σ

theorem small_coord {x : Fin b → 𝓞 E} {R : ℝ} (hr : 0 ≤ R) (e : energy x ≤ R^2) :
    radius x R := by
  intro i σ
  apply (sq_le_sq₀ (norm_nonneg _) hr).mp
  refine le_trans ?_ e
  unfold energy
  exact le_trans (single_le_sum (f := fun τ : E →+* ℂ => ‖τ (x i)‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ σ))
    (single_le_sum (f := fun j => ∑ τ : E →+* ℂ, ‖τ (x j)‖^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))

theorem box_nonneg (E : Type) [Field E] [NumberField E] (b p : ℕ) :
    0 ≤ boxCost E b p := by
  unfold boxCost
  exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem box_cost {x : Fin b → 𝓞 E} {p : ℕ} (h : box p x) :
    energy x ≤ boxCost E b p := by
  unfold energy boxCost
  have aux (i : Fin b) : (∑ σ : E →+* ℂ, ‖σ (x i)‖ ^ 2) ≤
      ∑ σ : E →+* ℂ, (((p/2:ℕ):ℝ) * Erdos366.RingGate.mass σ)^2 :=
    sum_le_sum fun σ _ => pow_le_pow_left₀ (norm_nonneg _) (h i σ) _
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s := univ) fun i _ => aux i)

end
end Erdos366.CollisionGate
