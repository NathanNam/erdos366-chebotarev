import SK1162Tests
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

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


open Finset

omit [IsGalois ℚ E] in
/-- Spectral 4736–4741. The denominator can be chosen as a common power
of the product of generators of principal prime powers. The prescribed
set can be empty, and no other finite place divides the product. -/
theorem support1169 {X : Type} [Finite X] (x : X → E) (V : Finset (FinPlace E))
    (hv : ∀ a v, 1 < (v : FinPlace E).abv (x a) → v ∈ V) :
    ∃ d : 𝓞 E, d ≠ 0 ∧ (∀ v : FinPlace E, v ∉ V → v.abv (d:E) = 1) ∧
      ∀ a, IsIntegral ℤ ((d:E) * x a) := by
  obtain ⟨n,hn,h⟩ := FinPlace.exists_common_principal_pow E
  choose g hg using h
  let c := ∏ v ∈ V, g v
  have hc : c ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    exact mt Ideal.span_singleton_eq_bot.mpr
      ((hg v).symm ▸ pow_ne_zero n v.ne_bot)
  have hprod (v : FinPlace E) : v.abv (c:E) = ∏ w ∈ V, v.abv (g w : E) := by
    simp only [c,RingOfIntegers.coe_eq_algebraMap,map_prod]
  have hinside (v : FinPlace E) (hmem : v ∈ V) : v.abv (c:E) < 1 := by
    rw [hprod, Finset.prod_eq_single_of_mem v hmem, v.abv_of_span_eq_pow (hg v)]
    · exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.one_lt_step hn.ne')
    · exact fun w _ hw => FinPlace.abv_of_span_eq_pow_ne (hg w) hw.symm
  have hout (v : FinPlace E) (hmem : v ∉ V) : v.abv (c:E) = 1 := by
    rw [hprod]
    exact Finset.prod_eq_one fun w hw =>
      FinPlace.abv_of_span_eq_pow_ne (hg w) (fun e => hmem (e.symm ▸ hw))
  have small : ∀ᶠ m : ℕ in atTop, ∀ a, ∀ v ∈ V, v.abv (c:E) ^ m * v.abv (x a) ≤ 1 := by
    refine eventually_all.mpr fun a => V.eventually_all.mpr fun v hmem => ?_
    have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.abv.nonneg _) (hinside v hmem)).mul_const
      (v.abv (x a))
    rw [zero_mul] at hl
    exact hl.eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨m,hm⟩ := small.exists
  have hpow : ((c^m : 𝓞 E) : E) = (c : E)^m := by
    simp only [RingOfIntegers.coe_eq_algebraMap,map_pow]
  refine ⟨c^m,pow_ne_zero _ hc,fun v hmem => ?_,fun a => (FinPlace.isIntegral_iff _).mpr ?_⟩
  · rw [hpow,map_pow,hout _ hmem,one_pow]
  · intro v
    rw [hpow,map_mul,map_pow]
    by_cases hmem : v ∈ V
    · exact hm a v hmem
    rw [hout _ hmem,one_pow,one_mul]
    exact le_of_not_gt (fun h => hmem (hv a v h))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.support1169
