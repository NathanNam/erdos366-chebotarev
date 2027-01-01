import SK183BandSum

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


open OAI.NumberTheory.Transcendence.Arith.Gauge

/- Lift a finite list of prime fibres to a mean over all places.
No assumption of equal weights or unramified primes is used. -/
omit [IsGalois ℚ E] in
theorem chargeMean221 (F : Place E → ℝ) (a : ∀ p : Nat.Primes, PPlace E p.val → ℝ)
    (hinf : ∀ v, F (.inf v) = 0)
    (hF : ∀ p : Nat.Primes, ∀ v : PPlace E p.val, F (.fin v.val) = a p v)
    (hs : ∃ S : Finset Nat.Primes, ∀ p ∉ S, ∀ v : PPlace E p.val, a p v = 0) :
    HasMean F (∑' p : Nat.Primes, ∑ v : PPlace E p.val, v.place.weight * a p v) := by
  obtain ⟨S,hS⟩ := hs
  have hoff (v : FinPlace E) (h : v.resPrime ∉ S) : F (.fin v) = 0 :=
    (hF v.resPrime ⟨v,rfl⟩).trans (hS v.resPrime h _)
  have hmem (v : FinPlace E) (h : v.resPrime ∈ S) : v ∈ fibres177 E S :=
    Finset.mem_biUnion.mpr ⟨v.resPrime,h,Finset.mem_image.mpr ⟨⟨v,rfl⟩,Finset.mem_univ _,rfl⟩⟩
  have hl : Light F := by
    rw [light_iff_eventually, Place.eventually_iff_fin]
    filter_upwards [(fibres177 E S).finite_toSet.eventually_cofinite_notMem] with v hv
    exact hoff v (fun h => hv (hmem v h))
  refine ⟨hl,?_⟩
  have hf : Function.HasFiniteSupport (fun v => v.weight * F v) :=
    hl.hasFiniteSupport.mul_right _
  rw [mean_place,Place.finsum_split hf]
  simp only [hinf,mul_zero,Finset.sum_const_zero,zero_add]
  rw [finsum_eq_sum_of_support_subset _ (s := fibres177 E S)]
  · rw [sumFibres177,tsum_eq_sum (s := S) (fun p hp => by simp [hS p hp])]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hF p v]; rfl
  · intro v hv
    by_contra h
    exact hv (by simp only [hoff v (fun he => h (hmem v he)),mul_zero])

def chargeFlag221 (T : Family E) : Place E → ℝ
  | .inf _ => 0
  | .fin v => (T v.resPrime ⟨v,rfl⟩).w * Real.log v.resPrime.val

omit [IsGalois ℚ E] in
theorem applyFlag221 (T : Family E) (p : Nat.Primes) (v : PPlace E p.val) :
    chargeFlag221 T (.fin v.val) = (T p v).w * Real.log p.val := by
  obtain ⟨v,hv⟩ := v
  obtain rfl : p = v.resPrime := Subtype.ext hv.symm
  rfl

omit [IsGalois ℚ E] in
theorem flagMean221 (T : Family E) (hT : Wdata x y T) :
    HasMean (chargeFlag221 T) (flagMass T) := by
  refine chargeMean221 _ (fun p v => (T p v).w * Real.log p.val)
    (fun _ => rfl) (applyFlag221 T) ?_
  obtain ⟨S,hS⟩ := hT.2
  exact ⟨S,fun p hp v => by rw [hS p hp v,zero_mul]⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.chargeMean221
#print axioms Erdos366.Skeleton.Neutral.chargeFlag221
#print axioms Erdos366.Skeleton.Neutral.applyFlag221
#print axioms Erdos366.Skeleton.Neutral.flagMean221
