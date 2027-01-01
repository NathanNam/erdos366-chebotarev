import E57Kernel
import E57Same
namespace Erdos366.Edge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

variable [Fintype ι] (ρ : ι → ℝ) (e : n → ι) (l : n → ℝ)
variable {σ : R →+* ℂ} (hd : DenseRange σ)
variable {U L : Matrix n n ℂ} (hu : ∀ k r, U k r ≠ 0 → l k ≤ l r)
  (hl : ∀ t i, L t i ≠ 0 → l i ≤ l t)
  (hi : Function.Injective l)
  (hdiag : ∀ i, U i i * scale ρ e i * L i i = 1)

def transmission (U L C B Λ V : Matrix n n ℂ) :=
  U * Λ * L - U * Λ * (B * C) * Λ * L - V

def direct (U C B Λ : Matrix n n ℂ) :=
  -(U * Λ * B * C * U⁻¹)

def conjugate (U B Λ : Matrix n n ℂ) :=
  U * Λ * B * (U⁻¹).map star

/-- Coefficientwise accuracy on the full disk with support over the original ring. -/
def Within (ρ : ι → ℝ) (σ : R →+* ℂ) (ε : ℝ)
    (p : n → n → (ι →₀ ℕ) → Prop)
    (F : (ι → ℂ) → Matrix n n ℂ) (P : Matrix n n (MvPolynomial ι R)) : Prop :=
  ∀ k i, Fits (p k i) (P k i) ∧ ∀ z ∈ disk ρ,
    ‖MvPolynomial.eval₂ σ z (P k i) - F z k i‖ < ε

variable [CompactSpace (↥(disk ρ))]

omit [Fintype n] [DecidableEq n] [Fintype ι] in
theorem select_poly {p : n → n → (ι →₀ ℕ) → Prop} {F : (ι → ℂ) → Matrix n n ℂ}
    (h : ∀ k i, Near (disk ρ) σ (p k i) (fun z => F z.val k i)) {ε : ℝ} (he : 0 < ε) :
    ∃ P, Within ρ σ ε p F P := by
  choose P hp hq using fun k i => near_get (h k i) he
  exact ⟨Matrix.of P,fun k i => ⟨hp k i,fun z hz => hq k i ⟨z,hz⟩⟩⟩

variable {B : (ι → ℂ) → Matrix n n ℂ} {C : Matrix n n ℂ}
  (hb : Mat (polyRing (disk ρ) σ hd) (fun z => B z.val))

include hu hl hi hdiag hb in
theorem build_A (C : Matrix n n ℂ) {ε : ℝ} (he : 0 < ε) :
    ∃ P, Within ρ σ ε (Trans e l)
      (fun z => transmission U L C (B z) (rotateRow ρ e z) (diagonal (z ∘ e))) P := by
  apply select_poly ρ _ he
  intro k i
  have h := near_add (near_linear ρ e l hd hu hl hi hdiag k i)
    (near_both ρ e l hd hu hl (negative (mat_mul hb (mat_const C))) k i)
  simp only [mul_neg,neg_mul,Matrix.neg_apply,Matrix.sub_apply] at h
  convert h using 1
  funext z
  simp only [transmission,Matrix.sub_apply,← sub_eq_add_neg]
  exact sub_right_comm _ _ _

include hu hb in
theorem build_P (C : Matrix n n ℂ) {ε : ℝ} (he : 0 < ε) :
    ∃ P, Within ρ σ ε (fun k _ => Local e l k)
      (fun z => direct U C (B z) (rotateRow ρ e z)) P := by
  apply select_poly ρ _ he
  intro k i
  have h := near_left ρ e l hd hu
    (negative (mat_mul (mat_mul hb (mat_const C)) (mat_const U⁻¹))) k i
  simpa only [direct,Matrix.mul_assoc,mul_neg] using h

include hu hb in
theorem build_Q {ε : ℝ} (he : 0 < ε) :
    ∃ P, Within ρ σ ε (fun k _ => Local e l k)
      (fun z => conjugate U (B z) (rotateRow ρ e z)) P := by
  apply select_poly ρ _ he
  intro k i
  have h := near_left ρ e l hd hu (mat_mul hb (mat_const ((U⁻¹).map star))) k i
  simpa only [conjugate,Matrix.mul_assoc] using h
end
end Erdos366.Edge
