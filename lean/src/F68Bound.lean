import F68Cut

namespace Erdos366.Frob
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}

variable {q : Nat.Primes} {i : ℕ} {Y : ℝ}

theorem top_mono (q : Nat.Primes) {m M : ℕ} (hle : m ≤ M) (n L : ℕ) :
    top q n L m ≤ top q n L M := by
  have h := prime_gt q
  rw [top_min,top_min,ceiling,ceiling]
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.le (Nat.sub_le_sub_right hle L)) (Real.log_pos h).le)

/-- Rescale the two energy bounds simultaneously. In particular this
does not change the supplied precision of either arithmetic input. -/
theorem down_energy (q : Nat.Primes) (i : ℕ)
    (he : ∀ᵐ z ∂logHaar, z * f z ≤ Y) :
    ∀ᵐ z ∂logHaar, z * f ((q.val:ℝ)^i*z) ≤ (q.val:ℝ)^(-(i:ℤ)) * Y := by
  have hp : 0 < (q.val:ℝ)^i := pow_pos (zero_lt_one.trans (prime_gt _)) _
  filter_upwards [scaled_ae hp he] with z hz
  rw [zpow_neg,zpow_natCast,le_inv_mul_iff₀ hp,← mul_assoc]
  exact hz

theorem down_precision (q : Nat.Primes) (i : ℕ)
    (he : ∀ᵐ z ∂logHaar, z * f z ≤ top q n L m) :
    ∀ᵐ z ∂logHaar, z * f ((q.val:ℝ)^i*z) ≤ top q n L m := by
  filter_upwards [down_energy q i he] with z hz
  rw [zpow_neg,zpow_natCast] at hz
  have h := one_le_pow₀ (prime_gt q).le (n := i)
  exact hz.trans (mul_le_of_le_one_left (top_nonneg ..) (inv_le_one_of_one_le₀ h))

theorem down_contact (q : Nat.Primes) (i : ℕ)
    {G H : Fontaine.Branch q E} [IsGalois ℚ E]
    (hcontact : contact 0 G (i:ℤ) H = (q.val:ℝ)^(-(i:ℤ)) * Y)
    (he : ∀ᵐ z ∂logHaar, z * f z ≤ ((j-k+1:ℕ):ℝ)*Y) :
    ∀ᵐ z ∂logHaar, z * f ((q.val:ℝ)^i*z) ≤ ((j-k+1:ℕ):ℝ)*contact 0 G (i:ℤ) H := by
  simp only [hcontact, mul_left_comm ((j-k+1:ℕ):ℝ) ((q.val:ℝ)^(-(i:ℤ))) Y]
  exact down_energy q i he

end
end Erdos366.Frob
