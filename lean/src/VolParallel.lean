import Mathlib.Data.Sigma.Order
import VolLocal

/-! Coordinate-wise exchanges at one positive level. The number of
active coordinates of each pair can differ, including zero. -/
namespace Global366.SlotEnergy.Component.Volume
open Matrix TwoLines
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {I : Type} [Fintype I] [LinearOrder I] {J : I → Type}
  [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)]

theorem upper_family (A : ∀ i, Matrix (J i) (J i) ℂ) (ht : ∀ i, (A i).IsUpperTriangular)
    (hu : ∀ i j, ‖A i j j‖ = 1) : Built (blockDiagonal' A) := by
  let _ : LinearOrder (Σ i, J i) := inferInstanceAs (LinearOrder (Lex (Sigma J)))
  apply Built.upper
  · rintro ⟨i,u⟩ ⟨j,v⟩ h
    by_cases e : i = j
    · subst j
      rw [blockDiagonal'_apply_eq]
      change Sigma.Lex (· < ·) (fun _ => (· < ·)) (⟨i,v⟩ : Sigma J) ⟨i,u⟩ at h
      apply ht i
      change v < u
      cases h with
      | left _ _ he => exact (lt_irrefl _ he).elim
      | right _ _ he => exact he
    · exact blockDiagonal'_apply_ne A u v e
  · rintro ⟨i,u⟩
    rw [blockDiagonal'_apply_eq,hu]

theorem lower_family (A : ∀ i, Matrix (J i) (J i) ℂ) (ht : ∀ i, (A i).IsLowerTriangular)
    (hu : ∀ i j, ‖A i j j‖ = 1) : Built (blockDiagonal' A) := by
  let _ : LinearOrder (Σ i, J i) := inferInstanceAs (LinearOrder (Lex (Sigma J)))
  apply Built.lower
  · rintro ⟨i,u⟩ ⟨j,v⟩ h
    by_cases e : i = j
    · subst j
      rw [blockDiagonal'_apply_eq]
      change Sigma.Lex (· < ·) (fun _ => (· < ·)) (⟨i,u⟩ : Sigma J) ⟨i,v⟩ at h
      apply ht i
      change u < v
      cases h with
      | left _ _ he => exact (lt_irrefl _ he).elim
      | right _ _ he => exact he
    · exact blockDiagonal'_apply_ne A u v e
  · rintro ⟨i,u⟩
    rw [blockDiagonal'_apply_eq,hu]

theorem parallel (m : I → Move) (a b : I → ℕ) (k : ℕ) :
    Built (blockDiagonal' fun i => inputMinor ℂ (m i) (a i) (b i) k) := by
  have hu := upper_family (fun i => matchingChange ℂ (m i) (a i) (b i) k)
    (fun i => (change_upper ℂ (m i) (a i) (b i) k).1) (by
      intro i j
      have h := congrArg (fun z : ℂ => ‖z‖) ((change_upper ℂ (m i) (a i) (b i) k).2 j)
      rw [norm_pow,norm_one] at h
      nlinarith [norm_nonneg (matchingChange ℂ (m i) (a i) (b i) k j j)])
  apply Built.cancel hu
  rw [← blockDiagonal'_mul]
  simp only [factor]
  exact lower_family _ (fun i => (output_lower ℂ (m i) (a i) (b i) k).1)
    (fun i j => by rw [(output_lower ℂ (m i) (a i) (b i) k).2 j,norm_one])

end
end Global366.SlotEnergy.Component.Volume
#print axioms Global366.SlotEnergy.Component.Volume.parallel
