import AF21Zero
import Y19Stabilization

namespace Erdos366.Fibres
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Global366 Global366.Jet Erdos366.Layer
open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable {ι : Type} {r m : ℕ}

open Erdos366.Diagonal Erdos366.Primary Erdos366.Flag Erdos366.Bands
open scoped Classical

variable {α : Type} [Finite α] {J : α → Type} [∀ i, Fintype (J i)]
    (pos : ∀ i, J i → Fin m) (τ : ∀ i, J i → Layer.Slot p E) (q : ∀ i, J i → ℕ)

def High (p : Nat.Primes) (C : ℝ) (P : ℕ) (H : ℝ) : Prop :=
  C * (1 + (-Real.log ‖(P:ℂ_[p])‖)) < H

theorem ge_zero (p : Nat.Primes) (P : ℕ) : 0 ≤ -Real.log ‖(P:ℂ_[p])‖ :=
  neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))

/-- One threshold before the multiplier, dimension, graph coefficients,
coordinates and weight vector. Only the scalar inputs and weight bound
enter its construction. The whole base interval is contained in [1,∞). -/
theorem uniform_graph (ht : ∀ i, Distinct (pos i) (τ i)) (U : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 0 < P → ∀ H : ℝ, High p C P H →
      ∀ (i : α) (u : ℝ), 1 ≤ u →
      ∀ {r : ℕ} (X : Fin m → Fin r) (D : Fin m → Fin r → 𝓞 E), Function.Injective X →
      (∀ a, Outer X (D a)) → ∀ (F : Coordinates p E r) (w : Fin r → ℝ),
      (∀ j, 0 ≤ w j) → (∀ j, w j ≤ U) →
      realCost (τ i) (q i) P (graph (pos i) X D) F (fun j => u*w j) (u*H) =
        signedCost (τ i) (q i) F (fun k j => (graph (pos i) X D k j : E))
          (fun j => u*w j) + addCost (τ i) (q i) P := by
  obtain ⟨C,hC,h⟩ := uniform_threshold (fun i => total (pos i) (τ i) (q i))
    (fun i => ∑ k, (p.val:ℝ)^(-(τ i k).1) * (q i k:ℝ)) (fun _ : Fin 1 => U) 1 one_pos
  refine ⟨C,hC,?_⟩
  intro P hP H hH i u hu r X D hx ha F w hw hw'
  obtain ⟨hH',hs⟩ := h _ (ge_zero p P) H hH
  obtain ⟨h₁,h₂⟩ := hs i u hu
  have hp := (one_pos.trans_le hu).le
  have hb := graph_free (pos i) X D (τ i) (ht i) hx ha
  refine stable_real (τ i) (q i) P (graph (pos i) X D) F hb hP _
    (realContinuous ..) (realExact (τ i) (q i) P (graph (pos i) X D) F) _ _ (fun j => mul_nonneg hp (hw j))
    (mul_nonneg hp hH'.le) ?_ ?_
  · rw [zero_graph (pos i) _ _ (ht i) X D F hx ha]
    exact h₁.le
  · intro j
    rw [zero_graph (pos i) _ _ (ht i) X D F hx ha]
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (hw' j) hp) _) (h₂ 0).le

end
end Erdos366.Fibres
