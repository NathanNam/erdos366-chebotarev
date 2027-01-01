import J57Bound
import J57Error
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

open scoped MatrixOrder ComplexOrder
variable [Fintype ι] (ρ : ι → ℝ) (T : Matrix n n ℂ)


def Inputs (H : ℝ) (a : ℕ → n → ℂ) (u : n → ℂ) (r : ℕ) : Prop :=
  Small u H ∧ ∀ j < r, Small (a j) H

omit [Fintype n] [DecidableEq n] in
theorem weaken {H c : ℝ} {s : n → ℂ} (h : Small s H) (hc : H ≤ c) :
    Small s c := fun i => (h i).trans hc

omit [Fintype n] [DecidableEq n] in
theorem small_star {H : ℝ} {s : n → ℂ} (h : Small s H) : Small (star s) H := by
  intro i
  change ‖star (s i)‖ ≤ H
  rw [norm_star]
  exact h i

omit [Fintype n] [DecidableEq n] in
theorem Inputs.tail {H : ℝ} {a : ℕ → n → ℂ} {u : n → ℂ} {r : ℕ}
    (h : Inputs H a u (r+1)) : Inputs H a u r :=
  ⟨h.1,fun j hj => h.2 j (Nat.lt_succ_of_lt hj)⟩

variable {H : ℝ}

/-- All alphabets, embeddings and phases sharing a bound on the original
input vectors share a bound on the ideal vector. -/
theorem bounded_ideal (bs : List (Link ι n)) (hH : 0 ≤ H) :
    ∃ B : ℝ, H ≤ B ∧ ∀ z ∈ disk ρ, ∀ (a : ℕ → n → ℂ) (u : n → ℂ),
      Inputs H a u bs.length → Small (ideal ρ T z a u bs) B := by
  induction bs with
  | nil => exact ⟨H,le_rfl,fun _ _ _ _ h => h.1⟩
  | cons b bs ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨V,c,hv,hc,hvct⟩ := coeff_bound ρ T b bs
    have h0 := hH.trans hB
    refine ⟨(1 + V + 3 * (Fintype.card n : ℝ) * c) * B,?_,?_⟩
    · apply hB.trans
      apply le_mul_of_one_le_left h0
      exact (le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right (by positivity))
    intro z hz a u hin
    obtain ⟨hV,hc'⟩ := hvct z hz
    have ht := hb z hz a u hin.tail
    have ha := weaken (hin.2 bs.length (Nat.lt_succ_self _)) hB
    rw [ideal]
    exact ideal_step h0 hv hc hc' hV ht ha (small_star ha)
end
end Erdos366.Chain
