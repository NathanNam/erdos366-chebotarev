import Read78
import Mathlib.Analysis.Real.Sqrt

namespace Erdos366.BatchGate
open NumberField OAI.NumberTheory.Transcendence.Arith Erdos366.RingGate
open Erdos366.AgreeGate Erdos366.CollisionGate
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E]

open Finset
variable {b : ℕ}

/-- Squared triangle bound with the exact square-root cross term. -/
theorem join_sq {I : Type} [Fintype I] {u v w : I → ℝ} {N C B : ℝ}
    (n : 0 ≤ N) (c : 0 ≤ C) (a : 0 ≤ B)
    (nz : ∀ i, 0 ≤ w i) (point : ∀ i, w i ≤ u i + v i)
    (hu : ∑ i, u i ^ 2 ≤ N * C^2) (hv : ∑ i, v i ^ 2 ≤ N * B^2) :
    (∑ i, w i ^ 2) ≤ N * (C+B)^2 := by
  have mix : (∑ i, u i*v i) ≤ N*C*B := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt univ u v).trans ?_
    refine (mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
    rw [Real.sqrt_mul n,Real.sqrt_mul n,Real.sqrt_sq c,Real.sqrt_sq a]
    apply le_of_eq
    calc
      _ = (Real.sqrt N)^2*C*B := by ring
      _ = _ := by rw [Real.sq_sqrt n]
  refine (sum_le_sum (s := univ) (fun i _ => pow_le_pow_left₀ (nz i) (point i) 2)).trans ?_
  have dbl (i : I) : (u i + v i)^2 = u i ^ 2 + v i ^ 2 + 2 * (u i * v i) := by ring
  simp only [dbl,sum_add_distrib,← mul_sum]
  linarith only [hu,hv,mix]

def sizes {I : Type} (x : I → Fin b → 𝓞 E)
    (j : I × Fin b × (E →+* ℂ)) := ‖j.2.2 (x j.1 j.2.1)‖

theorem sum_energy {I : Type} [Fintype I] (x : I → Fin b → 𝓞 E) :
    ∑ j, sizes x j ^ 2 = ∑ i, energy (x i) := by
  simp only [Fintype.sum_prod_type,sizes,energy]

theorem join_energy {I : Type} [Fintype I] (H : ℕ)
    (x y : I → Fin b → 𝓞 E) (C B : ℝ) (c : 0 ≤ C) (a : 0 ≤ B)
    (hx : (∑ i, energy (x i)) ≤ Fintype.card I * C)
    (hy : (∑ i, energy (y i)) ≤ Fintype.card I * B) :
    (∑ i, energy ((H:𝓞 E) • x i + y i)) ≤
      Fintype.card I * ((H:ℝ)*Real.sqrt C + Real.sqrt B)^2 := by
  rw [← sum_energy (fun i => (H:𝓞 E) • x i + y i)]
  refine join_sq (u := fun j => (H:ℝ) * sizes x j) (v := sizes y)
    (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _) (fun j => norm_nonneg _) ?_ ?_ ?_
  · rintro ⟨i,j,σ⟩
    change ‖σ (((H:𝓞 E) * x i j + y i j : 𝓞 E) : E)‖ ≤
      (H:ℝ) * ‖σ (x i j)‖ + ‖σ (y i j)‖
    simp only [map_add,map_mul,map_natCast]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_natCast]
  · simp only [mul_pow,← mul_sum,sum_energy,Real.sq_sqrt c]
    rw [mul_left_comm (Fintype.card I:ℝ)]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  · rw [sum_energy,Real.sq_sqrt a]
    exact hy

end
end Erdos366.BatchGate
