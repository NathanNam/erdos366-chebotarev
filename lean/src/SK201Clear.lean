import SK183ScalarRun
import OAI.NumberTheory.Transcendence.Arith.Place.Value

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)



/-- A fixed rational integer with exactly the permitted prime support. -/
def radical201 (E : Type) [Field E] [NumberField E] (Q : Finset Nat.Primes) : 𝓞 E :=
  ∏ p ∈ Q, (p.val : 𝓞 E)

omit [IsGalois ℚ E] in
theorem radicalNe201 (Q : Finset Nat.Primes) : radical201 E Q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p _ => Nat.cast_ne_zero.mpr p.property.ne_zero

omit [IsGalois ℚ E] in
theorem radicalOff201 (Q : Finset Nat.Primes) (v : FinPlace E) (hv : v.resPrime ∉ Q) :
    v.abv (radical201 E Q : E) = 1 := by
  rw [radical201, RingOfIntegers.coe_eq_algebraMap, map_prod, map_prod]
  refine Finset.prod_eq_one fun p hp => ?_
  apply (v.abv_eq_one_iff (p.val : 𝓞 E)).mpr
  intro h
  have he : v.resPrime = p := Subtype.ext ((v.prime_mem_iff _ p.property).mp h)
  exact hv (he.symm ▸ hp)

omit [IsGalois ℚ E] in
theorem radicalOn201 (Q : Finset Nat.Primes) (v : FinPlace E) (hv : v.resPrime ∈ Q) :
    v.abv (radical201 E Q : E) < 1 := by
  apply (v.abv_lt_one_iff _).mpr
  exact v.asIdeal.mem_of_dvd
    (Finset.dvd_prod_of_mem (fun p : Nat.Primes => (p.val : 𝓞 E)) hv) v.resPrime_mem

/-- A common denominator at a prescribed set of rational primes. Taking
one sufficiently high power of the same integer works simultaneously at
every place above them, and leaves every other finite absolute value one. -/
theorem clear201 (E : Type) [Field E] [NumberField E] {I : Type} [Fintype I]
    (χ : I → E) (Q : Finset Nat.Primes)
    (h : ∀ v : FinPlace E, v.resPrime ∉ Q → ∀ i, v.abv (χ i) ≤ 1) :
    ∃ d : 𝓞 E, d ≠ 0 ∧ (∀ v : FinPlace E, v.resPrime ∉ Q → v.abv (d:E) = 1) ∧
      ∃ z : I → 𝓞 E, ∀ i, (z i : E) = (d:E) * χ i := by
  let a := radical201 E Q
  have hev : ∀ᶠ N : ℕ in atTop, ∀ p ∈ Q, ∀ v : PPlace E p.val, ∀ i,
      v.val.abv (a:E)^N * v.val.abv (χ i) ≤ 1 := by
    refine (eventually_all_finset _).mpr fun p hp => eventually_all.mpr fun v =>
      eventually_all.mpr fun i => ?_
    have he : v.val.resPrime = p := Subtype.ext v.property
    have ha : v.val.abv (a:E) < 1 := radicalOn201 Q v.val (he.symm ▸ hp)
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.val.abv.nonneg _) ha).mul_const
      (v.val.abv (χ i))
    rw [zero_mul] at hz
    exact hz.eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨N,hN⟩ := hev.exists
  have hunit (v : FinPlace E) (hv : v.resPrime ∉ Q) : v.abv ((a^N : 𝓞 E) : E) = 1 := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, map_pow]
    change v.abv (radical201 E Q : E) ^ N = 1
    rw [radicalOff201 Q v hv, one_pow]
  have hz (i : I) : IsIntegral ℤ (((a^N : 𝓞 E) : E) * χ i) := by
    apply (FinPlace.isIntegral_iff _).mpr
    intro v
    rw [map_mul]
    by_cases hv : v.resPrime ∈ Q
    · rw [RingOfIntegers.coe_eq_algebraMap, map_pow, map_pow]
      exact hN v.resPrime hv ⟨v,rfl⟩ i
    · rw [hunit v hv, one_mul]
      exact h v hv i
  exact ⟨a^N, pow_ne_zero _ (radicalNe201 Q), hunit, fun i => ⟨_,hz i⟩, fun _ => rfl⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.radical201
#print axioms Erdos366.Skeleton.Neutral.radicalNe201
#print axioms Erdos366.Skeleton.Neutral.radicalOff201
#print axioms Erdos366.Skeleton.Neutral.radicalOn201
#print axioms Erdos366.Skeleton.Neutral.clear201
