import V19TargetPi
import V19TargetCut

namespace Erdos366.FiniteImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type} (τ : ι → Layer.Slot p E) (q : ι → ℕ) (x : Tilt p)

/-- The precision condition is separate for every nonzero occurrence.
This is valid even if the same row is requested repeatedly. -/
theorem target_killed (hx : x ≠ 0) (L : ℕ)
    (hL : ∀ i, 0 < q i → ∃ n : ℕ,
      (p.val:ℝ)^(τ i).1 * nu p x ≤ (n:ℝ) * Real.log p.val ∧ q i+n-1 ≤ L) :
    ∀ y : targetQuot τ q x, (p.val:(prism p).R E)^L • y = 0 := by
  intro y
  let e := cutEquiv (cutoff p ((prism p).R E) x) (parameter τ) q
  apply e.injective
  rw [map_smul,map_zero]
  exact funext fun i => slot_killed (τ i) (q i) x hx L (hL i) (e y i)

variable [Fintype ι]

/-- The truncated target has a finite refinement over A in the
normalization with valuation of p equal to one. -/
theorem target_refined (hx : x ≠ 0) :
    RRefined (prism p) (algebraMap (prism p).A ((prism p).R E))
      (targetQuot τ q x) ((∑ i, (q i:ℝ)) * ord p ((prism p).θ (bracket p x))) := by
  let e := cutEquiv (cutoff p ((prism p).R E) x) (parameter τ) q
  rw [Finset.sum_mul]
  apply transport_refined _ _ e.symm
  exact pi_refined _ _ _ _ (fun i => slot_refined (τ i) (q i) x hx)

/-- Spectral 7954–7959 in natural units, including zero energy. -/
theorem target_length (hx : x ≠ 0) :
    RLength (prism p) (algebraMap (prism p).A ((prism p).R E)) (targetQuot τ q x) *
      Real.log p.val = nu p x * ∑ i, (q i:ℝ) := by
  rw [(rrefined_sized _ _ (target_refined τ q x hx)).eq_length,nu_eq,val0_bracket]
  ring

end
end Erdos366.FiniteImage
