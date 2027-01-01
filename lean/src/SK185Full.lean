import SK185Box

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

omit [Fintype A] in
/-- Divide a putative relation by a largest coefficient at v.
The resulting integral relation has a coefficient one, contradicting
independence of the reduced rows. No archimedean choice enters. -/
theorem full185 (v : FinPlace E) (W : Matrix (Fin N) A (𝓞 E))
    (h : fullAt v W) : LinearIndependent E (fun j a => (W j a : E)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  by_contra hne
  obtain ⟨r,_,hr⟩ := Finset.univ.exists_max_image (fun j => v.abv (c j))
    ⟨i,Finset.mem_univ _⟩
  have hpos : 0 < v.abv (c r) := (v.abv.pos hne).trans_le (hr i (Finset.mem_univ _))
  have hr' : c r ≠ 0 := fun e => hpos.ne' (by rw [e,map_zero])
  let z (j : Fin N) : IntegersAt v :=
    ⟨algebraMap E v.place.Completion (c j / c r),by
      change ‖algebraMap E v.place.Completion (c j / c r)‖ ≤ 1
      rw [Place.norm_algebraMap]
      change v.abv (c j / c r) ≤ 1
      rw [map_div₀,div_le_one hpos]
      exact hr j (Finset.mem_univ _)⟩
  let α := (IntegersAt v).toSubring.subtype
  have hi : Function.Injective α := fun _ _ he => Subtype.ext he
  have hz : z r = 1 := by
    apply hi
    rw [map_one]
    change algebraMap E v.place.Completion (c r / c r) = 1
    rw [div_self hr',map_one]
  have rel (a : A) : ∑ j, z j * Erdos366.RingGate.embed v (W j a) = 0 := by
    have he := congrFun hc a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
    have hf : ∑ j, c j / c r * (W j a : E) = 0 := by
      simp_rw [div_mul_eq_mul_div]
      rw [← Finset.sum_div,he,zero_div]
    apply hi
    rw [map_sum,map_zero]
    have hg := congrArg (algebraMap E v.place.Completion) hf
    rw [map_sum,map_zero] at hg
    simp only [map_mul] at hg ⊢
    exact hg
  let π := IsLocalRing.residue (IntegersAt v)
  have hc' : π (z r) = 0 := by
    refine Fintype.linearIndependent_iff.mp h (fun j => π (z j)) ?_ r
    funext a
    have he := congrArg π (rel a)
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,
      map_sum,map_mul,map_zero] at he ⊢
    exact he
  exact one_ne_zero (by rw [hz,map_one] at hc';exact hc')

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.full185
