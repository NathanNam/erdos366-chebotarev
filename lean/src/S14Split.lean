import S14Bezout
import S14Residue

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

theorem opposite_unit (ht : t = s+d) (hd : ¬ (PPlace.ofHom p g).val.f ∣ d) :
    ‖(actual t g).e (actual s g).ξ‖ = 1 := by
  obtain ⟨b,hb⟩ := residue_point g hd
  exact le_antisymm ((actual t g).bound _) (hb.ge.trans (witness g g ht b))

theorem split_pos (ht : t = s+d) (hd : ¬ (PPlace.ofHom p g).val.f ∣ d) :
    IsCoprime (slotXi (prism p) s g) (slotXi (prism p) t g) ∧
    contact s g t g = 0 := by
  have hu := opposite_unit g ht hd
  exact ⟨coprime_of_norm g g _ _ hu,by rw [contact,hu,Real.log_one,neg_zero,zero_div]⟩

theorem split_shifts (hd : ¬ ((PPlace.ofHom p g).val.f:ℤ) ∣ t - s) :
    IsCoprime (slotXi (prism p) s g) (slotXi (prism p) t g) ∧
    contact s g t g = 0 := by
  rcases le_total s t with hst|hts
  · apply split_pos g (show t = s+((t-s).toNat:ℤ) by omega)
    intro he
    apply hd
    rw [← Int.toNat_of_nonneg (sub_nonneg.mpr hst)]
    exact_mod_cast he
  · have hz : ¬ (PPlace.ofHom p g).val.f ∣ (s-t).toNat := by
      intro he
      apply hd
      rw [← neg_sub s t,dvd_neg,← Int.toNat_of_nonneg (sub_nonneg.mpr hts)]
      exact_mod_cast he
    obtain ⟨ha,hb⟩ := split_pos g (show s = t+((s-t).toNat:ℤ) by omega) hz
    exact ⟨ha.symm,contact_symm.trans hb⟩

end
end Erdos366.Sep
