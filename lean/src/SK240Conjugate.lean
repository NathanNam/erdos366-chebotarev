import SK225End
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas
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


omit [IsGalois ℚ E] in
/-- Distinct field automorphisms have distinct reductions outside a fixed
finite exceptional set. For each pair just one integral witness is needed. -/
theorem separateAut240 :
    ∀ᶠ v : FinPlace E in cofinite, ∀ σ τ : Gal(E/ℚ),
      (∀ a : 𝓞 E, v.abv (σ a - τ a) < 1) → σ = τ := by
  refine eventually_all.mpr fun σ => eventually_all.mpr fun τ => ?_
  by_cases he : σ = τ
  · exact Eventually.of_forall fun _ _ => he
  have hn : ∃ a : 𝓞 E, σ a ≠ τ a := by
    by_contra! h
    apply he
    apply AlgEquiv.ext
    intro z
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 E) z
    rw [map_div₀, map_div₀, ← RingOfIntegers.coe_eq_algebraMap,
      ← RingOfIntegers.coe_eq_algebraMap, h a, h b]
  obtain ⟨a,ha⟩ := hn
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_one (sub_ne_zero.mpr ha))]
    with v hv
  exact fun h => ((h a).ne hv).elim

/-- The chosen Frobenius operators transform by conjugation away from
finitely many places. No estimate for the exceptional set is used. -/
theorem conjugate240 (g : Gal(E/ℚ)) :
    ∀ᶠ v : FinPlace E in cofinite, frob (g • v) = g * frob v * g⁻¹ := by
  filter_upwards [separateAut240 (E := E)] with v hv
  suffices eq : g⁻¹ * frob (g • v) * g = frob v by
    rw [← eq]
    group
  apply hv
  intro a
  have h := frob_spec (g • v) (RingOfIntegers.mapRingHom g.toRingHom a)
  change (g • v).abv (frob (g • v) (g a) - g (a : E) ^ (g • v).resPrime.val) < 1 at h
  rw [FinPlace.resPrime_smul, FinPlace.abv_smul, map_sub, map_pow, AlgEquiv.symm_apply_apply] at h
  let y := (a : E) ^ v.resPrime.val
  change v.abv (g.symm (frob (g • v) (g a)) - frob v a) < 1
  rw [show g.symm (frob (g • v) (g a)) - frob v a =
    (g.symm (frob (g • v) (g a)) - y) + -(frob v a - y) by ring]
  refine (v.isNonarchimedean _ _).trans_lt (max_lt h ?_)
  rw [v.abv.map_neg]
  exact frob_spec v a

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.separateAut240
#print axioms Erdos366.Skeleton.Neutral.conjugate240
