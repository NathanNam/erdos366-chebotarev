import Q18ValChoices
import Q18PathReindex

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable {J K : Type} [Fintype J] [Fintype K] {m : ℕ}

/-- The denominator correction reindexes by the same bijection as the
integral colength. The standard multipliers need not agree. -/
theorem volume_reindex (e : K ≃ J) (τ : J → Layer.Slot p E) (q : J → ℕ)
    (F : Coordinates p E m) (u : Fin m → Tilt p) (b : J → Fin m → E)
    (hu : ∀ j, u j ≠ 0) (hb : Independent τ b) :
    volume (τ ∘ e) (q ∘ e) F u (b ∘ e) = volume τ q F u b := by
  classical
  let B := standard p b
  let C : Clearing p (b ∘ e) :=
    ⟨B.scale ∘ e,fun j => B.ne (e j),B.lift ∘ e,fun j => B.rep (e j)⟩
  have he : adjusted (τ ∘ e) (q ∘ e) F u C = adjusted τ q F u B := by
    unfold adjusted
    exact congrArg₂ (· - ·)
      (colength_reindex e τ q F u B.lift (cleared_pivots τ F u hu hb B))
      (Equiv.sum_comp e (fun j => charge τ q j (B.scale j)))
  exact (adjusted_eq (τ ∘ e) (q ∘ e) F u hu (b ∘ e)
    (independent_reindex e τ b hb) C (standard p (b ∘ e))).trans he

end
end Erdos366.Flag
