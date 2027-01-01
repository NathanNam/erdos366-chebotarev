import S14Decay
import S14Shift
import S14Split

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

theorem uniformizer_max (s : ℤ) (hc : Close g h 0) (π : 𝓞 E)
    (hπ : ‖g π‖ = radius g) :
    ‖(actual s h).e (actual s g).ξ‖ = ‖g π - h π‖ := by
  have hle := witness g h (s := s) (t := s) (d := 0) (by simp) π
  rw [pow_zero,pow_one] at hle
  exact le_antisymm (upper_equal g h s (norm_nonneg _) (contraction g h hc π hπ)) hle

/-- The three contact formulas in 6180–6199, in increasing shift order.
Residue agreement is tested on the integer ring. -/
theorem contact_cases (w : PPlace E p) (ht : t = s+d) :
    (¬ Close g h d → contact s g t h = 0) ∧
    (Close g h d → d = 0 → ∀ π : 𝓞 E, ‖g π‖ = radius g →
      contact s g t h = (p.val:ℝ)^(-s) * (-Real.log ‖g π-h π‖)) ∧
    (Close g h d → d ≠ 0 →
      contact s g t h = (p.val:ℝ)^(-t) * (Real.log p.val / w.val.e)) := by
  refine ⟨fun hc => (far_case g h ht hc).2.2,?_,fun hc hd => unequal_formula g h w ht hd hc⟩
  intro hc hd π hπ
  subst d
  have e : t = s := by omega
  rw [e]
  rw [contact,uniformizer_max g h s hc π hπ,zpow_neg,div_eq_mul_inv,mul_comm]

theorem same_branch (w : PPlace E p) (hlt : s < t) :
    contact s g t g = if (w.val.f:ℤ) ∣ t-s then
      (p.val:ℝ)^(-t) * (Real.log p.val / w.val.e) else 0 := by
  rw [← (place_indices g w).1]
  split
  next hd =>
    apply unequal_formula g g w (show t = s+((t-s).toNat:ℤ) by omega) (by omega)
    apply (close_same g).mpr
    rw [← Int.toNat_of_nonneg (show 0 ≤ t-s by omega)] at hd
    exact_mod_cast hd
  next hd => exact (split_shifts g hd).2

end
end Erdos366.Sep
