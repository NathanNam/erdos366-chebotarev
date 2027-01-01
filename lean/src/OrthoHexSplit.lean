import OrthoHex

/-! The three remaining blocks of the actual limiting squared norm.
Only columns in the symmetric output need inverse binomial weights. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open SymStep GainLink Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {n : ℕ} {S : Type}

variable [Fintype S]

def otherHS (X : Matrix (Coord n S) (Coord n S) ℂ) :=
  (∑ i : Fin (n+1), ∑ s : S, ‖X (.inl i) (.inr s)‖^2) +
  (∑ s : S, ∑ j : Fin (n+1),
    ‖Inputs.idealRow (fun l => X (.inr s) l) (.inl j)‖^2 /
      coordWeight (.inl j : Coord n S)) +
  (∑ s : S, ∑ t : S, ‖X (.inr s) (.inr t)‖^2)

theorem otherHS_nonneg (X : Matrix (Coord n S) (Coord n S) ℂ) : 0 ≤ otherHS X := by
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      div_nonneg (sq_nonneg _) (coordWeight_pos _).le
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype S] in
private theorem scalar_entry (X : Matrix (Coord n S) (Coord n S) ℂ)
    (i : Coord n S) (s : S) :
    ‖Inputs.idealRow (fun l => X i l) (.inr s)‖^2 /
      coordWeight (.inr s : Coord n S) = ‖X i (.inr s)‖^2 := by
  exact div_one _

variable {K : Type} [Field K] [NumberField K]
    (X : (K →ₐ[ℚ] ℂ) → Matrix (Coord n S) (Coord n S) ℂ) (τ : K →ₐ[ℚ] ℂ)

theorem idealHS2_split
    (h : ∀ i j : Fin (n+1), X τ (.inl i) (.inl j) =
      (Real.exp (-gs n 0 i.val) : ℂ) * hexInv n i j) :
    Inputs.idealHS2 (fun ρ i j => X ρ i j) τ = ((n:ℝ)+1) + otherHS (X τ) := by
  unfold Inputs.idealHS2
  simp only [Fintype.sum_sum_type,sum_add_distrib,scalar_entry]
  rw [corner_sum (X τ) h]
  unfold otherHS
  ring

theorem idealHS2_floor
    (h : ∀ i j : Fin (n+1), X τ (.inl i) (.inl j) =
      (Real.exp (-gs n 0 i.val) : ℂ) * hexInv n i j) :
    (n:ℝ)+1 ≤ Inputs.idealHS2 (fun ρ i j => X ρ i j) τ := by
  rw [idealHS2_split X τ h]
  exact le_add_of_nonneg_right (otherHS_nonneg _)

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms otherHS_nonneg
#print axioms idealHS2_split
#print axioms idealHS2_floor
