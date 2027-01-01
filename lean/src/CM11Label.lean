import CM11Places
namespace Erdos366.SplitDigits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.BatchGate Erdos366.DigitPrice
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]

/-- Reduction to the prime field. This only uses inertia degree one. -/
def toPrime (sp : Split E p) (v : PPlace E p) :
    (𝓞 E ⧸ v.val.asIdeal) ≃+* ZMod p := by
  letI : Finite (𝓞 E ⧸ v.val.asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ v.val.ne_bot
  letI : Fintype (𝓞 E ⧸ v.val.asIdeal) := Fintype.ofFinite _
  refine (ZMod.ringEquivOfPrime _ (Fact.out : p.Prime) ?_).symm
  rw [← Nat.card_eq_fintype_card]
  change Ideal.absNorm v.val.asIdeal = p
  rw [v.val.absNorm_eq,(sp v.val v.property).2,pow_one,v.property]

/-- Reduce the g-conjugate at the single specified place v. -/
def coord (sp : Split E p) (v : PPlace E p) (g : Gal(E/ℚ)) :
    𝓞 E →+* ZMod p :=
  (toPrime sp v).toRingHom.comp
    ((Ideal.Quotient.mk v.val.asIdeal).comp (RingOfIntegers.mapRingHom g.toRingHom))

theorem coord_zero (sp : Split E p) (v : PPlace E p) (g : Gal(E/ℚ)) (x : 𝓞 E) :
    coord sp v g x = 0 ↔ x ∈ primeAt v g := by
  change toPrime sp v (Ideal.Quotient.mk v.val.asIdeal
    (RingOfIntegers.mapRingHom g.toRingHom x)) = 0 ↔ _
  rw [map_eq_zero_iff _ (toPrime sp v).injective,Ideal.Quotient.eq_zero_iff_mem]
  rfl

/-- The actual integer label a in [0,p) is unique and g(x)-a lies in v. -/
theorem label (sp : Split E p) (v : PPlace E p) (g : Gal(E/ℚ)) (x : 𝓞 E) (a : ℕ)
    (ha : a < p) :
    (coord sp v g x).val = a ↔
    RingOfIntegers.mapRingHom g.toRingHom x - (a : 𝓞 E) ∈ v.val.asIdeal := by
  have hz : (coord sp v g x).val = a ↔ coord sp v g x = a := by
    refine ⟨fun he => by rw [← he,ZMod.natCast_zmod_val],fun he => ?_⟩
    rw [he,ZMod.val_natCast,Nat.mod_eq_of_lt ha]
  rw [hz,← sub_eq_zero,← map_natCast (coord sp v g),← map_sub,coord_zero]
  change RingOfIntegers.mapRingHom g.toRingHom (x - a) ∈ v.val.asIdeal ↔ _
  rw [map_sub,map_natCast]

end
end Erdos366.SplitDigits
