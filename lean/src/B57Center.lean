import B57Base
namespace Erdos366.Head
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise Erdos366.Chain
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R] [Fintype ι]
variable (ρ : ι → ℝ) (T : Matrix n n ℂ) (bs : List (Link ι n))
  (e : n → ι) (μ : ℕ → n → ℂ) (c : ℝ)

/-- Spectral 4450–4456. The X component is independent of all inputs,
so conjugation of each translation preserves additivity. -/
theorem circuit_add (z : ι → ℂ) (a a' : ℕ → n → ℂ) (w w' : n → ℂ) :
    (run (w+w') z (circuit ρ (a+a') bs)).W =
      (run w z (circuit ρ a bs)).W + (run w' z (circuit ρ a' bs)).W := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hx (u : n → ℂ) (v : ℕ → n → ℂ) :=
      same_run u 0 z (circuit_same ρ v bs)
    simp only [circuit,run,step,turned,from_factors,moved,shift,ih,hx (w+w') (a+a'),
      hx w a,hx w' a',Pi.add_apply,mulVec_add,star_add]
    abel

theorem circuit_sub (z : ι → ℂ) (a μ : ℕ → n → ℂ) (w : n → ℂ) :
    (run w z (circuit ρ (a-μ) bs)).W - (run w z (circuit ρ a bs)).W =
      (run 0 z (circuit ρ (-μ) bs)).W := by
  have h := circuit_add ρ bs z a (-μ) w 0
  rw [add_zero,← sub_eq_add_neg] at h
  rw [h,add_sub_cancel_left]

/-- The same offset works simultaneously for every assignment. -/
theorem restore (z : ι → ℂ) (a : ℕ → n → ℂ) (u : n → ℂ) :
    (Real.exp c : ℂ) • (state ρ T bs e μ z a u).W =
      (Real.exp c : ℂ) • (rotateRow ρ e z *ᵥ (run (T *ᵥ u) z (circuit ρ a bs)).W)
        + offset ρ T bs e μ c z := by
  have h := circuit_add ρ bs z a (-μ) (T *ᵥ u) 0
  rw [add_zero, ← sub_eq_add_neg] at h
  simp only [offset, state, target, turned, h, zero_sub, mulVec_zero, mulVec_add, smul_add]

theorem restore_X (z : ι → ℂ) (a : ℕ → n → ℂ) (u : n → ℂ) :
    (Real.exp (2*c) : ℂ) • (state ρ T bs e μ z a u).X = tensor ρ T bs e μ c z := by
  simp only [state, tensor, target, turned,
    same_run (T *ᵥ u) 0 z (circuit_same ρ (a - μ) bs),
    same_run (T *ᵥ (0 : n → ℂ)) 0 z (circuit_same ρ (0 - μ) bs)]

end
end Erdos366.Head

