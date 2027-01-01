import V19Difference
import V19Kernel
import V19TargetZero

namespace Erdos366.FiniteImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer
open Erdos366.Flag
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type} [Fintype ι] {m : ℕ} (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    (P : ℕ) (a : ι → Fin m → (prism p).R E) (F : Coordinates p E m)
    (u : Fin m → Tilt p) (x : Tilt p) (L : ℕ)

/-- Spectral 8056–8062, both equalities on a piece at constant energies.
The reading is determined by reduction of the original rows. The target
retains a component for every occurrence. The sector mass R is arbitrary. -/
theorem finite_increment (hx : x ≠ 0) (hL : enough τ q x L) :
    ∃! ψ : readingType (m:=m) τ q x L, reads τ q P a x L ψ ∧
    ∀ R : ℝ, let V := corrections F u x L
    R * (aLength p ((prism p).R E) (cols p E x L m ⧸ (V ⊓ LinearMap.ker ψ)) -
      aLength p ((prism p).R E) (cols p E x L m ⧸ V)) =
      R * aLength p ((prism p).R E) (V.map ψ) ∧
    R * aLength p ((prism p).R E) (V.map ψ) =
      R * (nu p x * ∑ i, (q i : ℝ) - finiteCost τ q P a F u x) := by
  obtain ⟨ψ,hψ,hu⟩ := rows_descend τ q P a x L hx hL
  obtain ⟨h₁,h₂⟩ := difference τ q P a F u x L hx ψ hψ
  exact ⟨ψ,⟨hψ,fun R => ⟨congrArg (R * ·) h₁,congrArg (R * ·) h₂⟩⟩,fun χ hχ => hu χ hχ.1⟩

end
end Erdos366.FiniteImage
