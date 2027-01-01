import S14Local

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Jets NumberField
open scoped TensorProduct
variable {p : Nat.Primes} {F : Fontaine p} {E : Type} [Field E] [NumberField E]
variable {s t : ℤ} {d : ℕ}

variable [IsGalois ℚ E] (g h : Fontaine.Branch p E)

theorem improve (hc : Close g h 0) (π : 𝓞 E) (hπ : ‖g π‖ = radius g)
    {B : ℝ} (H : ∀ a : 𝓞 E, ‖g a-h a‖ ≤ B) (x : 𝓞 E) :
    ‖g x-h x‖ ≤ max ‖g π-h π‖ (radius g * B) := by
  have hlocal := local_loss g h hc π hπ H _ (residue_power g x)
  rw [RingOfIntegers.coe_eq_algebraMap,map_sub,map_pow,map_sub,map_pow,map_sub,map_pow] at hlocal
  have hb := close_bound g h hc x
  rw [pow_zero,pow_one] at hb
  have hp := (shrink_residue g h x hb).trans
    (mul_le_mul_of_nonneg_left (H x) (radius_pos g).le)
  have ho := le_sub (hp.trans (le_max_right ‖g π-h π‖ _)) hlocal
  have hid (a b c d : ℂ_[p]) : (a-b)-((a-c)-(b-d)) = c-d := by ring
  rwa [hid] at ho

theorem contraction (hc : Close g h 0) (π : 𝓞 E) (hπ : ‖g π‖ = radius g) (x : 𝓞 E) :
    ‖g x-h x‖ ≤ ‖g π-h π‖ := by
  let D := ‖g π-h π‖
  have iter (n : ℕ) (y : 𝓞 E) : ‖g y-h y‖ ≤ max D ((radius g)^n) := by
    induction n generalizing y with
    | zero =>
      rw [pow_zero]
      exact le_max_of_le_right (le_sub (Fontaine.branch_norm g y) (Fontaine.branch_norm h y))
    | succ n ih =>
      refine (improve g h hc π hπ ih y).trans (max_le (le_max_left ..) ?_)
      rw [mul_max_of_nonneg _ _ (radius_pos g).le,pow_succ']
      exact max_le (le_max_of_le_left (mul_le_of_le_one_left (norm_nonneg _) (radius_lt_one g).le))
        (le_max_right ..)
  have hlim := (tendsto_const_nhds (x := D)).max
    (tendsto_pow_atTop_nhds_zero_of_lt_one (radius_pos g).le (radius_lt_one g))
  rw [max_eq_left (show 0 ≤ D from norm_nonneg _)] at hlim
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun n => iter n x)

end
end Erdos366.Sep
