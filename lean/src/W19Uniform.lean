import W19Source

namespace Erdos366.FrameCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage

variable {p : Nat.Primes} {E : Type} [Field E]
    {ι : Type} (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    {J n L : ℕ} {X : ℝ}

/-- The same precision works simultaneously at all value-group energies
up to X. This is the truncation part of the frame choice at 8002–8014. -/
theorem common_precision (hJ : ∀ i, q i ≤ J)
    (hn : ∀ i, 0 < q i → (p.val:ℝ)^(τ i).1 * X ≤ (n:ℝ) * Real.log p.val)
    (hL : J + n - 1 ≤ L) :
    ∀ x : Tilt p, nu p x ≤ X → enough τ q x L := by
  intro x hx i hi
  refine ⟨n,le_trans (mul_le_mul_of_nonneg_left hx ?_) (hn i hi),?_⟩
  · positivity
  · have := hJ i
    omega

end
end Erdos366.FrameCost
