import OrthoBound

/-! Conditional bound on the project's squared Hilbert-Schmidt norm.
The two unit tests and scalar shape are hypotheses on the given rows. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open SymStep GainLink Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {n : ℕ} {S : Type}

variable {K : Type} [Field K] [NumberField K] [Fintype S]
    (X : (K →ₐ[ℚ] ℂ) → Matrix (Coord n S) (Coord n S) ℂ) (τ : K →ₐ[ℚ] ℂ)

theorem paired_idealHS2_le
    (h : ∀ i j : Fin (n+1), X τ (.inl i) (.inl j) =
      (Real.exp (-gs n 0 i.val) : ℂ) * hexInv n i j)
    (hc : ColumnBudget (X τ)) (hr : RowBudget (X τ)) (hp : ScalarShape (X τ)) :
    Inputs.idealHS2 (fun ρ i j => X ρ i j) τ ≤ (n:ℝ) + ((Fintype.card S:ℝ)+1)^2 := by
  rw [idealHS2_split X τ h]
  linarith only [paired_otherHS_le (X τ) hc hr hp]

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms paired_idealHS2_le
