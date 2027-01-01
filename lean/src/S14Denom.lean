import S14Radius

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open NumberField

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]

variable (g : Fontaine.Branch p E)

theorem divide_at (x π : 𝓞 E) (hx : ‖g x‖ ≤ ‖g π‖) (hπ : ‖g π‖ = radius g) :
    ∃ a b : 𝓞 E, ‖g b‖ = 1 ∧ b*x = π*a := by
  let v := (PPlace.ofHom p g).val
  have hp : 0 < ‖g π‖ := hπ.symm ▸ radius_pos g
  have hn : (π:E) ≠ 0 := fun h => (ne_of_gt hp) (by rw [h,map_zero,norm_zero])
  have hi : v.valuation E ((x:E) / π) ≤ 1 := by
    apply (v.abv_le_one_iff _).mp
    rw [PPlace.abv_ofHom, map_div₀, norm_div]
    exact (div_le_one hp).mpr hx
  obtain ⟨a,b,h⟩ := v.exists_primeCompl_mul_eq_of_integer _ hi
  refine ⟨a,b,?_,?_⟩
  · rw [← PPlace.abv_ofHom p, FinPlace.abv_eq_one_iff]
    exact b.property
  · apply IsFractionRing.injective (𝓞 E) E
    rw [map_mul,map_mul]
    rw [div_mul_eq_mul_div] at h
    have he := (div_eq_iff hn).mp h
    rw [mul_comm, ← RingOfIntegers.coe_eq_algebraMap x, he, mul_comm]

theorem residue_power (x : 𝓞 E) :
    ‖g (x ^ (p.val ^ (PPlace.ofHom p g).val.f) - x : 𝓞 E)‖ ≤ radius g := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_sub (algebraMap (𝓞 E) E),
    map_pow (algebraMap (𝓞 E) E), map_sub g, map_pow g]
  exact radius_bound g (dvd_refl _) x

theorem residue_gt : 1 < p.val ^ (PPlace.ofHom p g).val.f :=
  one_lt_pow₀ p.prop.one_lt (PPlace.ofHom p g).val.f_pos.ne'

end
end Erdos366.Sep
