import S14Residue

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open NumberField

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]

variable (g : Fontaine.Branch p E)

/-- Absolute value of a uniformizer for the prime attached to g. -/
def radius : ℝ := (PPlace.ofHom p g).val.step⁻¹

theorem radius_pos : 0 < radius g :=
  inv_pos.mpr (PPlace.ofHom p g).val.step_pos

theorem radius_lt_one : radius g < 1 :=
  inv_lt_one_of_one_lt₀ (PPlace.ofHom p g).val.one_lt_step

theorem radius_log :
    Real.log (radius g) = -(Real.log p.val) / ((PPlace.ofHom p g).val.e : ℝ) := by
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  rw [radius, Real.log_inv, FinPlace.step, (PPlace.ofHom p g).property,
    Real.log_rpow hp, div_eq_mul_inv, mul_comm, neg_mul]

theorem radius_iff (a : 𝓞 E) :
    ‖g a‖ ≤ radius g ↔ a ∈ (PPlace.ofHom p g).val.asIdeal := by
  rw [← PPlace.abv_ofHom p, radius]
  simpa only [pow_one, Nat.cast_one, zpow_neg, zpow_one] using
    ((PPlace.ofHom p g).val.mem_pow_iff a 1).symm

theorem prime_le_radius : ‖(p.val : ℂ_[p])‖ ≤ radius g := by
  have h := (radius_iff g (p.val : 𝓞 E)).mpr (by
    rw [FinPlace.natCast_mem, (PPlace.ofHom p g).property])
  rwa [RingOfIntegers.coe_eq_algebraMap, map_natCast, map_natCast] at h

theorem radius_witness : ∃ a : 𝓞 E, ‖g a‖ = radius g := by
  obtain ⟨a,ha⟩ := (PPlace.ofHom p g).val.valuation_exists_uniformizer' E
  refine ⟨a, ?_⟩
  rw [← PPlace.abv_ofHom p, radius, ← zpow_neg_one, FinPlace.abv_eq_step_zpow_iff]
  exact ha

theorem radius_bound {d : ℕ} (hd : (PPlace.ofHom p g).val.f ∣ d) (a : 𝓞 E) :
    ‖(g a)^(p.val^d) - g a‖ ≤ radius g := by
  let v := (PPlace.ofHom p g).val
  have hv : v.resPrime.val = p.val := (PPlace.ofHom p g).property
  let F := 𝓞 E ⧸ v.asIdeal
  let : Field F := Ideal.Quotient.field v.asIdeal
  let : Fintype F := Fintype.ofFinite F
  have h : Fintype.card F = p.val^v.f := by
    rw [← Nat.card_eq_fintype_card, ← hv, ← v.absNorm_eq, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have ha : a^(p.val^d) - a ∈ v.asIdeal := by
    obtain ⟨r,hr⟩ := hd
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero,
      hr, pow_mul, ← h]
    exact FiniteField.pow_card_pow _ _
  have hb := (radius_iff g _).mpr ha
  rwa [RingOfIntegers.coe_eq_algebraMap, map_sub, map_pow, map_sub, map_pow] at hb

end
end Erdos366.Sep
