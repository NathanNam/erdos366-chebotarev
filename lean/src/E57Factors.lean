import E57Linear
namespace Erdos366.Edge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

variable [Fintype ι]
variable (ρ : ι → ℝ) (e : n → ι) (l : n → ℝ)
variable {σ : R →+* ℂ} (hd : DenseRange σ)
variable [CompactSpace (↥(disk ρ))]
variable {U L : Matrix n n ℂ}
variable (hu : ∀ k r, U k r ≠ 0 → l k ≤ l r)
  (hl : ∀ t i, L t i ≠ 0 → l i ≤ l t)


variable {F : ↥(disk ρ) → Matrix n n ℂ}
open MvPolynomial

include hu in
theorem near_left (hf : Mat (polyRing (disk ρ) σ hd) F) (k i : n) :
    Near (disk ρ) σ (Local e l k)
      (fun z => (U * rotateRow ρ e z.val * F z) k i) := by
  simp only [Matrix.mul_apply,rotation,Matrix.diagonal_apply]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  apply near_sum
  intro r
  by_cases h : U k r = 0
  · simp only [h,zero_mul]
    exact near_zero
  have ha := near_factor (X (e r))
    (fun P => fits_local e l k r P (hu k r h))
    (ap_mul (ap_const (U k r * scale ρ e r)) (hf r i))
  simp only [eval₂_X] at ha
  convert ha using 1
  funext z
  ring

include hu hl in
/-- Both boundary factors are restored, with multiplicity even if r = t. -/
theorem near_both (hf : Mat (polyRing (disk ρ) σ hd) F) (k i : n) :
    Near (disk ρ) σ (Trans e l k i)
      (fun z => (U * rotateRow ρ e z.val * F z * rotateRow ρ e z.val * L) k i) := by
  simp only [rotation,Matrix.mul_apply,Matrix.diagonal_apply]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_mul]
  apply near_sum
  intro t
  apply near_sum
  intro r
  by_cases hU : U k r = 0
  · simp only [hU,zero_mul]
    exact near_zero
  by_cases hL : L t i = 0
  · simp only [hL,mul_zero]
    exact near_zero
  have ha := near_factor (X (e r) * X (e t))
    (fun P => fits_pair e l k i r t P (hu k r hU) (hl t i hL))
    (ap_mul (ap_const (U k r * scale ρ e r * scale ρ e t * L t i)) (hf r t))
  simp only [eval₂_mul,eval₂_X] at ha
  convert ha using 1
  funext z
  ring
end
end Erdos366.Edge
