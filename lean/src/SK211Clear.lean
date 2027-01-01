import SK158Layer
import SK202Scaled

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


open ShortRows Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
variable (b : Stage d)

abbrev Active211 (g : Gal(E/ℚ)) (u : ℝ) (q : ℕ) :=
  { i : ↥d.positiveMass // q ≤ counts d.marked i.val g u }

/-- Coefficients of a cleared final row can be chosen before the
prime and before the actual short sheet. -/
theorem clear211 (hp : padded d b) (g : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u)
    {q : ℕ} (hq : 0 < q) (k : Coord n S) (hk : q ≤ finalOrders d.scalar n g u k) :
    ∃ (M : 𝓞 E) (a : Active211 d g u q → 𝓞 E), M ≠ 0 ∧
      ∀ t : Coord n S, ((∑ i, a i * b.rows (.inl i.val) t : 𝓞 E) : E) =
        (M : E) * d.rows.finalRows g u k t := by
  let R (i : Active211 d g u q) := fun j => (b.rows (.inl i.val) (b.yOrd.symm j) : E)
  let y := stageRow d b g u q ⟨k,hk⟩
  have hm : y ∈ Submodule.span E (Set.range R) := by
    have hv : y ∈ pureLayer d b.rows b.yOrd g u q := by
      rw [← stageRow_span d b hp g hu hq]
      exact Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩
    refine Submodule.span_mono ?_ hv
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun E (v := R)).mp hm
  obtain ⟨M,hM⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 E)) c
  choose a ha using hM
  refine ⟨M.val,a,nonZeroDivisors.coe_ne_zero _,fun t => ?_⟩
  have ht := congrFun hc (b.yOrd t)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,R,y,stageRow,Equiv.symm_apply_apply] at ht
  rw [← ht,Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (a i : E) = (M.val : E)*c i := ha i
  exact (congrArg (· * (b.rows (.inl i.val) t : E)) hi).trans (mul_assoc ..)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Active211
#print axioms Erdos366.Skeleton.Neutral.clear211
