import Y19StableBound

namespace Erdos366.Bands
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
open Erdos366.Flag Erdos366.Diagonal

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {α : Type} [Finite α] {ι : α → Type} [∀ i, Fintype (ι i)] {m : ℕ}
    (τ : ∀ i, ι i → Layer.Slot p E) (q : ∀ i, ι i → ℕ)
    (a : ∀ i, ι i → Fin m → 𝓞 E) (F : Coordinates p E m)

/-- Spectral 8079–8091. One constant works for every positive integral
multiplier and every frequency bounded below by l. The final change
of variables in the integral is separate. -/
theorem uniform_stable (w : Fin m → ℝ) (l : ℝ) (hl : 0 < l) (hw : ∀ j, 0 ≤ w j)
    (hb : ∀ i, Independent (τ i) (fun k j => (a i k j : E))) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 0 < P → ∀ H : ℝ,
      C * (1 + (-Real.log ‖(P:ℂ_[p])‖)) < H →
      ∀ (i : α) (u : ℝ), l ≤ u → ∀ A : (Fin m → ℝ) → ℝ → ℝ,
        Continuous (Function.uncurry A) →
        (∀ (t : Fin m → Tilt p) (z : Tilt p), (∀ j, t j ≠ 0) → z ≠ 0 →
          A (fun j => nu p (t j)) (nu p z) = finiteCost (τ i) (q i) P (rowsOver p (a i)) F t z) →
        A (fun j => u*w j) (u*H) =
          signedCost (τ i) (q i) F (fun k j => (a i k j : E)) (fun j => u*w j) +
            addCost (τ i) (q i) P := by
  obtain ⟨C,hC,h⟩ := uniform_threshold
    (fun i => signedCost (τ i) (q i) F (fun k j => (a i k j : E)) 0)
    (fun i => ∑ k, (p.val:ℝ)^(-(τ i k).1) * (q i k:ℝ)) w l hl
  refine ⟨C,hC,?_⟩
  intro P hP H hH i u hu A hc ha
  have hv : 0 ≤ -Real.log ‖(P:ℂ_[p])‖ :=
    neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))
  obtain ⟨hH',hs⟩ := h _ hv H hH
  obtain ⟨h₁,h₂⟩ := hs i u hu
  have hp := (hl.trans_le hu).le
  exact stable_real (τ i) (q i) P (a i) F (hb i) hP A hc ha _ _
    (fun j => mul_nonneg hp (hw j)) (mul_nonneg hp hH'.le) h₁.le (fun j => (h₂ j).le)

end
end Erdos366.Bands
