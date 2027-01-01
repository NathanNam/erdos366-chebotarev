import R68Relative
import R68Reflect

namespace Erdos366.Rho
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
open Erdos366.Cyclic
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}

variable [IsGalois ℚ E]
variable (Z) (I : Sector) (τ : Fontaine.Branch v.resPrime E)

theorem common_indices (q : Nat.Primes) (hm : l+1 < m) (hM : L+1 < M) :
    ∃ H D : ℕ, H+1 < D ∧ m ≤ D ∧ M ≤ D ∧
      l+1+(D-m) ≤ H+1 ∧ L+1+(D-M) ≤ H+1 ∧
      ceiling q (H+1) D = min (ceiling q (l+1) m) (ceiling q (L+1) M) := by
  let D := max m M
  let f := min (m-(l+1)) (M-(L+1))
  refine ⟨D-f-1,D,by omega,by omega,by omega,by omega,by omega,?_⟩
  have he : D-(D-f-1+1) = f := by omega
  unfold ceiling
  rw [he]
  have hp := (prime_gt q).le
  have hl := (Real.log_pos (prime_gt q)).le
  unfold f
  rcases le_total (m-(l+1)) (M-(L+1)) with h|h
  · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hp h) hl)]
  · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hp h) hl)]

theorem fixed_compare (hκ : 0 < κ) (hm : l+1 < m) (hM : L+1 < M)
    (hL : l+1 ≤ L+1) (hl : j+n-1 ≤ l+1)
    (hu : u ≠ 0) (hx : 0 < nu v.resPrime u) (hn : nu v.resPrime u ≤ (n:ℝ)*Real.log p)
    (hc : nu v.resPrime u ≤ ceiling v.resPrime (l+1) m)
    (hC : nu v.resPrime u ≤ ceiling v.resPrime (L+1) M)
    (hb : IsBand b) (hf : Window 0 f)
    (he : ∀ z, 0 < z → f z ≤ level b (nu v.resPrime u) z) :
    (baseJet Z I (l+1) m (monomial v.resPrime τ j) f).pull 0 (red Z E hL) =
    baseJet Z I (L+1) M (monomial v.resPrime τ j) f := by
  obtain ⟨H,D,hD,h1,h2,h3,h4,h5⟩ := common_indices v.resPrime hm hM
  have hΓ : nu v.resPrime u ≤ ceiling v.resPrime (H+1) D := h5.symm ▸ le_min hc hC
  have ha := relative Z I τ hκ hm hD h1 h3 hl hu hx hn hc hΓ hb hf he
  have hb' := relative Z I τ hκ hM hD h2 h4 (hl.trans hL) hu hx hn hC hΓ hb hf he
  have h₁ := fits_under (Z := Z) ⟨hκ,hm,hb⟩ ⟨hx.le,hc⟩ hf he
  have h₂ := fits_under (Z := Z) ⟨hκ,hM,hb⟩ ⟨hx.le,hC⟩ hf he
  rw [base_read I _ h₁] at ha ⊢
  rw [base_read I _ h₂] at hb' ⊢
  exact reflect Z hL (show L+1 ≤ H+1 by omega) _ _ (ha.trans hb'.symm)

end
end Erdos366.Rho
