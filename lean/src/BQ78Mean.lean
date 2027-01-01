import BQ78Energy

namespace Erdos366.BatchGate
open NumberField OAI.NumberTheory.Transcendence.Arith Erdos366.RingGate
open Erdos366.AgreeGate Erdos366.CollisionGate
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E]

open Finset
variable {b : ℕ} {W Y : Type}

def letter (H : ℕ) (f : W → Fin b → 𝓞 E) (u : Y → Fin b → 𝓞 E) (z : W × Y) :=
  (H:𝓞 E) • u z.2 + f z.1

def ceilingAt (p H : ℕ) (R : ℝ) (σ : E →+* ℂ) :=
  (H:ℝ)*max R (((p/2:ℕ):ℝ)*mass σ) + ((H/2:ℕ):ℝ)*mass σ

theorem letter_norm (p H : ℕ) (R : ℝ) (f : W → Fin b → 𝓞 E) (u : Y → Fin b → 𝓞 E)
    (sf : ∀ w, box H (f w)) (su : ∀ y, radius (u y) R ∨ box p (u y)) (z : W × Y)
    (i : Fin b) (σ : E →+* ℂ) :
    ‖σ (letter H f u z i)‖ ≤ ceilingAt p H R σ := by
  have up : ‖σ (u z.2 i)‖ ≤ max R (((p/2:ℕ):ℝ)*mass σ) := by
    rcases su z.2 with h|h
    · exact le_max_of_le_left (h i σ)
    · exact le_max_of_le_right (h i σ)
  change ‖σ (((H:𝓞 E) * u z.2 i + f z.1 i : 𝓞 E) : E)‖ ≤ _
  simp only [map_add,map_mul,map_natCast]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_natCast]
  exact add_le_add (mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _)) (sf z.1 i σ)

def limitSq (E : Type) [Field E] [NumberField E] (p b H : ℕ) (R t : ℝ) :=
  ((H:ℝ)*Real.sqrt (R^2 + Real.exp (-t)*boxCost E b p) + Real.sqrt (boxCost E b H))^2

theorem letter_energy [Fintype W] [Fintype Y] [Nonempty Y] (p H : ℕ) (R t : ℝ)
    (f : W → Fin b → 𝓞 E) (u : Y → Fin b → 𝓞 E) (sf : ∀ w, box H (f w))
    (su : (∑ y, energy (u y)) / (Fintype.card Y:ℝ) ≤ R^2 + Real.exp (-t)*boxCost E b p) :
    (∑ z, energy (letter H f u z)) ≤ (Fintype.card (W × Y):ℝ) * limitSq E p b H R t := by
  have pos : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have he := (div_le_iff₀ pos).mp su
  refine join_energy H (fun z : W × Y => u z.2) (fun z => f z.1)
    (R^2 + Real.exp (-t)*boxCost E b p) (boxCost E b H)
    (add_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le (box_nonneg E b p)))
    (box_nonneg E b H) ?_ ?_
  · rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
    rw [mul_assoc,mul_comm (Fintype.card Y:ℝ)]
    exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
  · refine (sum_le_sum (s := univ) fun z _ => box_cost (sf z.1)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]

end
end Erdos366.BatchGate
