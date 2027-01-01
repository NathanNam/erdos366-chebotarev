import SK315End
import SK309End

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


open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge

def quota317 (D : Mesh) (q : ℕ → ℕ) (s ρ : ℝ) (b r : ℕ) (p : Nat.Primes) : ℕ :=
  if p.val ≡ r [MOD b] then constQ200 D q s ρ p else 0

theorem mean317 (E : Type) [Field E] [NumberField E]
    (D : Mesh) (q : ℕ → ℕ) (b r : ℕ) {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ) :
    HasMean (scalarCost183 (fun v : FinPlace E => quota317 D q s ρ b r v.resPrime))
      (∑ m ∈ Finset.range D.N, (q m : ℝ) *
        ∑ p ∈ band315 D s ρ b r m, Real.log p.val) := by
  have hl : Light (scalarCost183 (fun v : FinPlace E => quota317 D q s ρ b r v.resPrime)) := by
    have h := constLight200 E D q s ρ
    rw [light_iff_eventually, Place.eventually_iff_fin] at h ⊢
    filter_upwards [h] with v hv
    rw [scalarCost183,quota317]
    split
    · exact hv
    · rw [Nat.cast_zero,zero_mul]
  refine ⟨hl,?_⟩
  have hf : Function.HasFiniteSupport (fun v => v.weight *
      scalarCost183 (fun w : FinPlace E => quota317 D q s ρ b r w.resPrime) v) :=
    hl.hasFiniteSupport.mul_right _
  rw [mean_place, Place.finsum_split hf]
  simp only [scalarCost183, mul_zero, Finset.sum_const_zero, zero_add]
  rw [finsum_eq_sum_of_support_subset _ (s := fibres177 E (finiteResonant183 D s ρ).toFinset)]
  · rw [sumFibres177, resonantUnion183, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [band315,Finset.sum_filter,Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hm := constOn200 D q hs hρ ((memCell183 D s ρ m p).mp hp)
      calc
        _ = ∑ v : PPlace E p.val, v.place.weight *
            ((↑(if p.val ≡ r [MOD b] then q m else 0) : ℝ) * Real.log p.val) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [quota317,show v.val.resPrime = p from Subtype.ext v.property, hm]
          rfl
        _ = _ := by
          rw [← Finset.sum_mul, Global366.sum_weights E p, one_mul]
          split <;> simp
    · intro m _ k _ hmk
      refine Finset.disjoint_left.mpr fun p hm hk => hmk ?_
      exact resonantUnique183 D hs hρ ((memCell183 D s ρ m p).mp hm)
        ((memCell183 D s ρ k p).mp hk)
  · intro v hv
    have h : ∃ m, resonant D s ρ v.resPrime m := by
      by_contra h
      exact hv (by simp [quota317,constOff200 D q h])
    exact Finset.mem_biUnion.mpr ⟨v.resPrime, (Set.Finite.mem_toFinset _).mpr h,
      Finset.mem_image.mpr ⟨⟨v,rfl⟩, Finset.mem_univ _, rfl⟩⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.quota317
#print axioms Erdos366.Skeleton.Neutral.mean317
