import S14Geo
import S14RadiusBranch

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

theorem le_sub {x y : ℂ_[p]} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x-y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (max_le hx (by rwa [norm_neg]))

theorem local_loss (hc : Close g h 0) (π : 𝓞 E) (hπ : ‖g π‖ = radius g)
    {B : ℝ} (H : ∀ a : 𝓞 E, ‖g a-h a‖ ≤ B)
    (x : 𝓞 E) (hx : ‖g x‖ ≤ radius g) :
    ‖g x-h x‖ ≤ max ‖g π-h π‖ (radius g * B) := by
  have Hx := close_bound g h hc x
  rw [pow_zero,pow_one] at Hx
  have hh := le_sub hx Hx
  rw [sub_sub_cancel] at hh
  obtain ⟨a,b,hb,hba⟩ := divide_at g x π (hx.trans_eq hπ.symm) hπ
  have hu (k : Fontaine.Branch p E) : k b * k x = k π * k a := by
    have hh' := congrArg (Fontaine.restriction k) hba
    rw [map_mul,map_mul] at hh'
    exact hh'
  have he : g b * (g x-h x) =
      (g π * (g a-h a) + (g π-h π) * h a) - (g b-h b) * h x := by
    linear_combination hu g - hu h
  rw [← one_mul ‖g x-h x‖,← hb,← norm_mul,he]
  apply le_sub
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul,hπ]
      exact le_max_of_le_right (mul_le_mul_of_nonneg_left (H _) (radius_pos g).le)
    · rw [norm_mul]
      exact le_max_of_le_left (mul_le_of_le_one_right (norm_nonneg _) (Fontaine.branch_norm h a))
  · rw [norm_mul,mul_comm]
    exact le_max_of_le_right (mul_le_mul hh (H b) (norm_nonneg _) (radius_pos g).le)

end
end Erdos366.Sep
