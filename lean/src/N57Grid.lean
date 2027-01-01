import N57Base
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Positivity
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A full grid of d-th roots in primitive-power order plus another copy of 1.
The symbol none is distinct from the index zero. -/
def gridValue (d : ℕ) (ζ : ℂ) : Option (Fin d) → ℂ
  | none => 1
  | some j => ζ ^ (j : ℕ)

variable {d : ℕ} {ζ : ℂ}

theorem grid_unit (hd : 2 < d) (hz : IsPrimitiveRoot ζ d) (j : Option (Fin d)) :
    ‖gridValue d ζ j‖ = 1 := by
  cases j with
  | none => exact norm_one
  | some j =>
    rw [gridValue,norm_pow, Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by omega),one_pow]

theorem grid_power_sum (hz : IsPrimitiveRoot ζ d) {k : ℕ} (hk : k ≠ 0) (hlt : k < d) :
    ∑ j, gridValue d ζ j ^ k = 1 := by
  rw [Fintype.sum_option]
  simp only [gridValue, one_pow]
  have he (i : ℕ) : (ζ ^ i) ^ k = (ζ ^ k) ^ i := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  have he' : (ζ ^ k) ^ d = 1 := by rw [← he d,hz.pow_eq_one,one_pow]
  simp only [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => (ζ ^ k) ^ i),
      geom_sum_eq (hz.pow_ne_one_of_pos_of_lt hk hlt),he', sub_self, zero_div,add_zero]

variable {P : Type} [Fintype P] [DecidableEq P] {m : P → ℕ}

/-- Actual product alphabet from Spectral 3556–3571. -/
def alphabet (m : P → ℕ) (ζ : P → ℂ) (a : ∀ p, Option (Fin (m p - 1))) : ℂ :=
  ∏ p, gridValue (m p - 1) (ζ p) (a p)

def bias (m : P → ℕ) : ℝ := (∏ p, (m p : ℝ))⁻¹

theorem alphabet_card (hm : ∀ p, 4 ≤ m p) :
    Fintype.card (∀ p, Option (Fin (m p - 1))) = ∏ p, m p := by
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_option, Fintype.card_fin]
  have hi := hm i
  omega

theorem alphabet_power_sum {ζ : P → ℂ} (hm : ∀ p, 4 ≤ m p)
    (hz : ∀ p, IsPrimitiveRoot (ζ p) (m p - 1)) {k : ℕ} (hk : k ≠ 0) (hlt : k ≤ 2) :
    ∑ a, alphabet m ζ a ^ k = 1 := by
  let f := fun p (j : Option (Fin (m p - 1))) => gridValue (m p - 1) (ζ p) j ^ k
  have hp : (∏ p, ∑ j, f p j) = 1 := by
    apply Finset.prod_eq_one
    intro p _
    have h := hm p
    exact grid_power_sum (hz p) hk (by omega)
  rw [Fintype.prod_sum] at hp
  simpa only [f, ← Finset.prod_pow,alphabet] using hp

end
end Erdos366.Noise
