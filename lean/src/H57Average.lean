import H57Majorant
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Erdos366.Phase Filter
open Matrix Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n S : Type} [Fintype ι] [Fintype n] [DecidableEq n]
variable (ρ : ι → ℝ)
variable (l : List (SignalNode ι S n)) (e k : n → ι) (p : n → ℝ)

variable {R : Type} [CommRing R] (τ : R →+* ℂ) (P : MvPolynomial ι R)

variable [Fintype S] [DecidableEq ι] [Nonempty S]

theorem rmean_major (f : S → ℝ) (b L δ : ℝ) :
    rmean (fun i => b * (f i / 2 + L + 2 * δ)) =
      b * (rmean f / 2 + L + 2 * δ) := by
  have h : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [rmean, ← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul, ← Finset.sum_div]
  field_simp

variable {α : Type} [Fintype α] [Nonempty α]
theorem major_average (η : ℝ) (b : ℕ) (v : α → ℂ) (t : (ι → ℂ) × ℂ) :
    rmean (fun s => rmean fun a : ι → α => major ρ l e k p τ P η b s (v ∘ a) t) =
      b * (observation ρ l e k p v t.1 / 2 + Real.log ‖value τ P t.1 t.2‖ + 2 * (η/3)) := by
  have : Nonempty (ι → α) := ⟨fun _ => Classical.choice ‹Nonempty α›⟩
  simp only [major,rmean_major]
  rfl

end
end Erdos366.Hermite
