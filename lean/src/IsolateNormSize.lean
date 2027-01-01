import CrossEnd
import SpliceEnd

namespace Global366.SlotEnergy.Component.Splice.Cross.Masked
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K : Type} [Field K] [NumberField K] {x y c d : K}
open Net

/-- Counting works with arbitrary frequency profiles, including quiet pieces. -/
theorem size (p : Samples K → Spec) (x y c d : K) (d₀ : Listing (Aut K)) (n J : ℕ) :
    Fintype.card (matrix n p label x y c d (schedule d₀ n J J)).S ≤
      2 * Fintype.card (Aut K) * J * (n+1) := by
  refine (count_more p label x y c d (beginNet K (Samples K) n)
    (start p n) (schedule d₀ n J J)).trans ?_
  rw [show Fintype.card (beginNet K (Samples K) n).S = 0 from (show Fintype.card Empty = 0 by simp),
    zero_add]
  exact Nat.mul_le_mul_right _ (schedule_length d₀ n J J)

theorem bound (p : Samples K → Spec) (x y c d : K) (d₀ : Listing (Aut K)) (J : ℕ)
    (hn : 1 ≤ n) :
    let A := matrix n p label x y c d (schedule d₀ n J J)
    ∀ (r : InfinitePlace K → A.S → ℝ) (τ : K →ₐ[ℚ] ℂ),
      ColumnBudgetTwo (limitRows A r τ) → RowBudgetTwo (limitRows A r τ) →
      Inputs.idealHS2 (fun ρ i j => limitRows A r ρ i j) τ <
        (coeff K J * (n:ℝ))^2 := by
  let A := matrix n p label x y c d (schedule d₀ n J J)
  have hc : A.Corner := corner_matrix x y c d p label n _
  have hp : Paths A.X := full_paths x y c d p label n _
  intro _ r τ h₁ h₂
  have hs := slack _ h₁ h₂ (shape hc hp r τ)
  have hb := polynomial hn (size p x y c d d₀ n J)
  rw [idealHS2_split (limitRows A r) τ (initial_correct hc r τ),coeff,mul_assoc 2]
  linarith only [hs,hb,Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) (Fintype.card A.S)]

end
end Global366.SlotEnergy.Component.Splice.Cross.Masked
open Global366.SlotEnergy.Component.Splice.Cross.Masked
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Masked.size
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Masked.bound
