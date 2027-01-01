import Mathlib.Algebra.Algebra.ZMod
import OAI.NumberTheory.Beal.Jets.PrismTensor

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open NumberField

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]

/-- A power of Frobenius moves some element unless the degree divides its exponent. -/
theorem moved {F : Type} [Field F] [Finite F] [CharP F p.val]
    {e d : ℕ} (h : Nat.card F = p.val^e) (hd : ¬ e ∣ d) :
    ∃ x : F, x^(p.val^d) ≠ x := by
  let : Fintype F := Fintype.ofFinite F
  let : Algebra (ZMod p.val) F := ZMod.algebra _ _
  have he : Module.finrank (ZMod p.val) F = e := by
    apply Nat.pow_right_injective p.prop.two_le
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p.val), ZMod.card] at h
    exact h
  by_contra! hf
  apply hd
  rw [← he, ← FiniteField.orderOf_frobeniusAlgHom]
  apply orderOf_dvd_of_pow_eq_one
  refine DFunLike.ext _ _ fun x => ?_
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card, AlgHom.one_apply]
  exact hf x

/-- Use the actual prime attached to the branch. Its inertia degree is read from
the cardinality of the integer quotient. No Galois assumption is needed. -/
theorem residue_point (g : Fontaine.Branch p E) {d : ℕ}
    (hd : ¬ (PPlace.ofHom p g).val.f ∣ d) :
    ∃ b : 𝓞 E, ‖(g b)^(p.val^d) - g b‖ = 1 := by
  let v := (PPlace.ofHom p g).val
  have hv : v.resPrime.val = p.val := (PPlace.ofHom p g).property
  let F := 𝓞 E ⧸ v.asIdeal
  let : Field F := Ideal.Quotient.field v.asIdeal
  have : CharP F p.val := by
    apply (CharP.charP_iff_prime_eq_zero p.prop).mpr
    rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem, v.natCast_mem]
    exact hv.dvd
  have h : Nat.card F = p.val^v.f := by
    rw [← hv, ← v.absNorm_eq, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  obtain ⟨x,hx⟩ := moved (p := p) h hd
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨b, ?_⟩
  have hb : b^(p.val^d) - b ∉ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_pow,sub_eq_zero]
    exact hx
  have h' := (v.abv_eq_one_iff _).mpr hb
  rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_pow] at h'
  rw [← map_pow, ← map_sub, ← PPlace.abv_ofHom p]
  exact h'

end
end Erdos366.Sep
