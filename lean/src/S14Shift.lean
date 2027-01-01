import S14Upper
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

theorem far_case (ht : t = s+d) (hc : ¬ Close g h d) :
    ‖(actual t h).e (actual s g).ξ‖ = 1 ∧
    IsCoprime (slotXi (prism p) s g) (slotXi (prism p) t h) ∧
    contact s g t h = 0 := by
  unfold Close at hc
  push Not at hc
  obtain ⟨b,hb⟩ := hc
  have hu := le_antisymm ((actual t h).bound _) (hb.trans (witness g h ht b))
  exact ⟨hu,coprime_of_norm g h _ _ hu,by rw [contact,hu,Real.log_one,neg_zero,zero_div]⟩

theorem deeper (ht : t = s+d) (hd : d ≠ 0) (hc : Close g h d) :
    ‖(actual t h).e (actual s g).ξ‖ = radius g := by
  refine le_antisymm
    (upper_mod g h (radius_pos g).le (radius_lt_one g) (prime_le_radius g) ht
      (close_bound g h hc)) ?_
  obtain ⟨b,hb⟩ := radius_witness h
  rw [← radius_eq g h] at hb
  have he : ‖(g b)^(p.val^d)‖ ≤ radius g := by
    have hw := close_bound g h hc b
    have hz := (IsUltrametricDist.norm_add_le_max ((g b)^(p.val^d)-h b) (h b)).trans
      (max_le hw hb.le)
    rwa [sub_add_cancel] at hz
  rw [norm_pow] at he
  have hlt : ‖g b‖ < 1 := by
    by_contra! hge
    exact (radius_lt_one g).not_ge ((one_le_pow₀ hge).trans he)
  have hle : ‖g b‖ ≤ radius g := by
    rwa [radius_iff,← FinPlace.abv_lt_one_iff,PPlace.abv_ofHom]
  have hpow : ‖(g b)^(p.val^d)‖ < ‖h b‖ := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_pos p.prop.pos d).ne'
    have hx := Nat.one_lt_pow hd p.prop.one_lt
    rw [hb,norm_pow,hk,pow_succ]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_lt
      (mul_lt_of_lt_one_left (radius_pos g) (pow_lt_one₀ (norm_nonneg _) hlt (by omega)))
  have h := witness g h ht b
  rwa [norm_sub_rev,Fontaine.norm_sub_of_lt hpow,hb] at h

theorem unequal_formula (w : PPlace E p) (ht : t = s+d) (hd : d ≠ 0) (hc : Close g h d) :
    contact s g t h = (p.val:ℝ)^(-t) * (Real.log p.val / w.val.e) := by
  rw [contact,deeper g h ht hd hc,radius_log_at g w,zpow_neg]
  simp only [div_eq_mul_inv]
  ring

end
end Erdos366.Sep
