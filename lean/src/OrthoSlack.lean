import OrthoEnd

/-! Bound the three blocks outside the normalized corner by a pair
of bounds of two on the squared cross norms. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open SymStep GainLink Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {n : ℕ} {S : Type}

variable (X : Matrix (Coord n S) (Coord n S) ℂ)

def ColumnBudgetTwo : Prop :=
  ∀ t : S, (∑ i : Fin (n+1), ‖X (.inl i) (.inr t)‖^2) ≤ 2

def RowBudgetTwo : Prop :=
  ∀ s : S, (∑ j : Fin (n+1),
    ‖Inputs.idealRow (fun l => X (.inr s) l) (.inl j)‖^2 /
      coordWeight (.inl j : Coord n S)) ≤ 2

theorem pairing_leTwo (hc : ColumnBudgetTwo X) (hr : RowBudgetTwo X) (s t : S) :
    ‖pairing X s t‖ ≤ 2 := by
  have h₁ : (∑ j : Fin (n+1), ‖normalizedRow X s j‖^2) ≤ 2 := by
    simp only [normalizedRow_sq]
    exact hr s
  unfold pairing
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun j => ‖normalizedRow X s j‖) (fun j => ‖X (.inl j) (.inr t)‖)).trans ?_
  have h₂ := mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt (hc t))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rwa [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h₂

theorem scalar_leTwo (hc : ColumnBudgetTwo X) (hr : RowBudgetTwo X) (hp : ScalarShape X)
    (s t : S) : ‖X (.inr s) (.inr t)‖ ≤ 2 := by
  rcases hp s t with h|h|h|h
  · norm_num [h]
  · norm_num [h]
  · rw [h]
    exact pairing_leTwo X hc hr s t
  · rw [h,norm_neg]
    exact pairing_leTwo X hc hr s t

variable [Fintype S]
theorem slack (hc : ColumnBudgetTwo X) (hr : RowBudgetTwo X) (hp : ScalarShape X) :
    otherHS X ≤ 4*(Fintype.card S:ℝ)+4*(Fintype.card S:ℝ)^2 := by
  unfold otherHS
  rw [sum_comm]
  have a : (∑ _ : S, (2:ℝ)) + (∑ _ : S, (2:ℝ)) = 4*(Fintype.card S:ℝ) := by
    simp
    ring
  refine add_le_add ((add_le_add (sum_le_sum fun s _ => hc s)
    (sum_le_sum fun s _ => hr s)).trans_eq a) ?_
  calc
    _ ≤ ∑ _ : S, ∑ _ : S, (2:ℝ)^2 :=
      sum_le_sum fun s _ => sum_le_sum fun t _ =>
        pow_le_pow_left₀ (norm_nonneg _) (scalar_leTwo X hc hr hp s t) 2
    _ = _ := by simp; ring

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms slack
