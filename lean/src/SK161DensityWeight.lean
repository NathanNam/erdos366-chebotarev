import SK161Density
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

open Erdos366.Skeleton.Prime (coefficient)
open IsDedekindDomain

omit [IsGalois ℚ E] in
/-- The average over one Frobenius element on an unramified rational
prime uses the very same weights as the sum in oldEstimate. -/
theorem old_coefficient_weight (σ : Gal(E/ℚ)) (p : Nat.Primes)
    (hu : ∀ v : FinPlace E, v.resPrime.val = p.val → v.e = 1) :
    coefficient {σ} p.val = ∑ v : PPlace E p.val,
      v.place.weight * (if frob v.val = σ then (1:ℝ) else 0) := by
  rw [coefficient,ite_eq_left hu]
  symm
  refine sum_bij (fun v _ => v.val) (fun v _ => mem_pPlaces.mpr v.property)
    (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
  · intro v hv
    exact ⟨⟨v,mem_pPlaces.mp hv⟩,mem_univ _,rfl⟩
  · intro v _
    simp only [mem_singleton,mul_ite,mul_one,mul_zero,PPlace.place,Place.weight,Place.deg_fin]

omit [IsGalois ℚ E] in
/-- The two unramifiedness checks used by the fixed-field estimate
and the window law both hold on the whole large set at once.
The different-ideal argument is the one in PrimeFibers.lean. -/
theorem old_unramified (q : ∀ G : ℕ, Plan d G) (hg : geometry d q) :
    ∀ᶠ G : ℕ in atTop, ∀ p ∈ large d (q G),
      (∀ v : FinPlace E, v.resPrime.val = p.val → v.e = 1) ∧
      (∀ v : PPlace E p.val, v.val.abv (discr E) = 1) := by
  have hu : ∀ᶠ v : FinPlace E in cofinite, v.abv (discr E) = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_one (Int.cast_ne_zero.mpr (discr_ne_zero E)))
  let A : Finset (FinPlace E) :=
    (Ideal.finite_factors (I := differentIdeal ℤ (𝓞 E)) differentIdeal_ne_bot).toFinset
  let B := (eventually_cofinite.mp hu).toFinset
  let bad := (A ∪ B).image (fun v : FinPlace E => v.resPrime)
  filter_upwards [disjointLarge d bad q hg] with G hG
  intro p hp
  have he (v : FinPlace E) (hv : v.resPrime.val = p.val) : v ∉ A ∪ B :=
    fun h => disjoint_left.mp hG (mem_image.mpr ⟨v,h,Subtype.ext hv⟩) hp
  constructor
  · intro v hv
    have hunr : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
      not_dvd_differentIdeal_iff.mp fun hd =>
        he v hv (mem_union_left _ (by unfold A; rw [Set.Finite.mem_toFinset]; exact hd))
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  · intro v
    exact of_not_not fun hf => he v.val v.property
      (mem_union_right _ (by unfold B; rw [Set.Finite.mem_toFinset]; exact hf))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_coefficient_weight
#print axioms Erdos366.Skeleton.Neutral.old_unramified
