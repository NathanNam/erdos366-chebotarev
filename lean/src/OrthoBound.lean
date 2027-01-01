import OrthoHexSplit

/-! Bound the three blocks outside the normalized corner by a pair
of unit-vector tests and scalar entries of magnitude at most one. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open SymStep GainLink Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {n : ℕ} {S : Type}

variable (X : Matrix (Coord n S) (Coord n S) ℂ)

def ColumnBudget : Prop :=
  ∀ t : S, (∑ i : Fin (n+1), ‖X (.inl i) (.inr t)‖^2) ≤ 1

def RowBudget : Prop :=
  ∀ s : S, (∑ j : Fin (n+1),
    ‖Inputs.idealRow (fun l => X (.inr s) l) (.inl j)‖^2 /
      coordWeight (.inl j : Coord n S)) ≤ 1

def normalizedRow (s : S) (j : Fin (n+1)) : ℂ :=
  Inputs.idealRow (fun l => X (.inr s) l) (.inl j) /
    (Real.sqrt (coordWeight (.inl j : Coord n S)) : ℂ)

def pairing (s t : S) : ℂ :=
  ∑ j : Fin (n+1), normalizedRow X s j * X (.inl j) (.inr t)

def ScalarShape : Prop :=
  ∀ s t : S, X (.inr s) (.inr t) = 0 ∨ X (.inr s) (.inr t) = 1 ∨
    X (.inr s) (.inr t) = pairing X s t ∨ X (.inr s) (.inr t) = -pairing X s t

theorem normalizedRow_sq (s : S) (j : Fin (n+1)) :
    ‖normalizedRow X s j‖^2 =
      ‖Inputs.idealRow (fun l => X (.inr s) l) (.inl j)‖^2 /
        coordWeight (.inl j : Coord n S) := by
  rw [normalizedRow,norm_div,div_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (coordWeight_pos _).le]

theorem pairing_le (hc : ColumnBudget X) (hr : RowBudget X) (s t : S) :
    ‖pairing X s t‖ ≤ 1 := by
  have h₁ : (∑ j : Fin (n+1), ‖normalizedRow X s j‖^2) ≤ 1 := by
    simp only [normalizedRow_sq]
    exact hr s
  unfold pairing
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun j => ‖normalizedRow X s j‖) (fun j => ‖X (.inl j) (.inr t)‖)).trans ?_
  have h₂ := mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt (hc t))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  simpa only [Real.sqrt_one,one_mul] using h₂

theorem scalar_le (hc : ColumnBudget X) (hr : RowBudget X) (hp : ScalarShape X)
    (s t : S) : ‖X (.inr s) (.inr t)‖ ≤ 1 := by
  rcases hp s t with h|h|h|h
  · simp [h]
  · simp [h]
  · rw [h]
    exact pairing_le X hc hr s t
  · rw [h,norm_neg]
    exact pairing_le X hc hr s t

variable [Fintype S]

theorem otherHS_le (hc : ColumnBudget X) (hr : RowBudget X)
    (hs : ∀ s t : S, ‖X (.inr s) (.inr t)‖ ≤ 1) :
    otherHS X ≤ 2*(Fintype.card S:ℝ)+(Fintype.card S:ℝ)^2 := by
  unfold otherHS
  rw [sum_comm,two_mul,sq]
  have h : (∑ _ : S, (1:ℝ)) = Fintype.card S := by simp
  refine add_le_add (add_le_add ((sum_le_sum fun s _ => hc s).trans_eq h)
    ((sum_le_sum fun s _ => hr s).trans_eq h)) ?_
  have hs' (s t : S) : ‖X (.inr s) (.inr t)‖^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hs s t) 2
  calc
    _ ≤ ∑ _ : S, ∑ _ : S, (1:ℝ) :=
      sum_le_sum fun s _ => sum_le_sum fun t _ => hs' s t
    _ = _ := by simp

theorem paired_otherHS_le (hc : ColumnBudget X) (hr : RowBudget X) (hp : ScalarShape X) :
    otherHS X ≤ 2*(Fintype.card S:ℝ)+(Fintype.card S:ℝ)^2 :=
  otherHS_le X hc hr (scalar_le X hc hr hp)

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms pairing_le
#print axioms otherHS_le
#print axioms paired_otherHS_le
