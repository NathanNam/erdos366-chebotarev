import SK183ScalarQ
import SK177Places

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Global366 Global366.SlotEnergy Erdos366.Skeleton.ShortRows
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (D : Mesh) (i : S) (σ : Gal(E/ℚ))
  (s ρ : ℝ)

/-- The actual finite-place contribution of a scalar band. -/
def poleSum183 :=
  ∑ p ∈ (finiteResonant183 D s ρ).toFinset, ∑ v : PPlace E p.val,
    v.val.place.weight * ((scalarQ183 d D i σ s ρ v.val : ℝ) * Real.log p.val)

/-- The prescribed costs vanish at infinity and outside the finite
fibres. Their mean is exactly the weighted sum over resonant primes. -/
theorem poleMean183 :
    HasMean (scalarCost183 (scalarQ183 d D i σ s ρ)) (poleSum183 d D i σ s ρ) := by
  have hl := scalarLight183 d D i σ s ρ
  refine ⟨hl,?_⟩
  have hs : Function.HasFiniteSupport (fun v =>
      v.weight * scalarCost183 (scalarQ183 d D i σ s ρ) v) :=
    hl.hasFiniteSupport.mul_right _
  let Q := (finiteResonant183 D s ρ).toFinset
  rw [mean_place,Place.finsum_split hs]
  simp only [scalarCost183,mul_zero,Finset.sum_const_zero,zero_add]
  rw [finsum_eq_sum_of_support_subset _ (s := fibres177 E Q)]
  · rw [sumFibres177,poleSum183]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v _ => ?_
    rw [v.property]
  · intro v hv
    have h : ∃ m, resonant D s ρ v.resPrime m := by
      by_contra h
      exact hv (by simp only [scalarOff183 d D i σ s ρ v h,Nat.cast_zero,zero_mul,mul_zero])
    exact Finset.mem_biUnion.mpr ⟨v.resPrime,(Set.Finite.mem_toFinset _).mpr h,
      Finset.mem_image.mpr ⟨⟨v,rfl⟩,Finset.mem_univ _,rfl⟩⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.poleSum183
#print axioms Erdos366.Skeleton.Neutral.poleMean183
