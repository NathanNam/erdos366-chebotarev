import SK171Mean
import SK149Stages
import SK149Tail

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8200

section
variable {E : Type} [Field E] [NumberField E] {x y : E}
    {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
    (d : Presentation x y P S L n)

/-- The first inverse power in geometry suffices since the contact is fixed. -/
theorem leafRatio (q : ∀ g, Plan d g) (h : geometry d q) (l : L) :
    Tendsto (fun g => ((q g).tag l).mass / (q g).out.mass) atTop (𝓝 1) := by
  have tiny_one : Tendsto (tiny 1) atTop (𝓝 0) := by
    change Tendsto (fun g : ℕ => 1 / (g:ℝ)^1) atTop (𝓝 0)
    simp only [pow_one,one_div]
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.2.2 1, tiny_one.eventually (gt_mem_nhds hε)] with g hg he
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hg l).1 he

/-- The finite weighted leaf sum converges to the required sum at the same place. -/
theorem weightedLeaves [IsGalois ℚ E] (p : Nat.Primes) (v : PPlace E p.val)
    (q : ∀ g, Plan d g) (h : geometry d q) :
    Tendsto (fun g => ∑ i : ↥d.positiveMass, ∑ l : L,
      (((q g).tag l).mass / (q g).out.mass) *
        (fullContactAt (d.mesh.z 0) d.mesh.M v (SlotEnergy.indicator d.marked i.val l) /
          share d l)) atTop (𝓝 (leafHere d p v)) := by
  unfold leafHere
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ => ?_
  simpa only [one_mul] using (leafRatio d q h l).mul_const
    (fullContactAt (d.mesh.z 0) d.mesh.M v (SlotEnergy.indicator d.marked i.val l) /
      share d l)
end

/-- From the finite marker bound along every geometric sequence to input 5.
The two outer cutoffs are independent of all calibration parameters. -/
theorem priorOfWeighted
    (h : ∀ {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
      {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
      (d : Presentation x y P S L n) (p : Nat.Primes) (v : PPlace E p.val)
      (sys : WindowPrice.System E) (q : ∀ g, Plan d g), geometry d q →
        ∀ᶠ g in atTop, (∑ i : ↥d.positiveMass, ∑ l : L,
          (((q g).tag l).mass / (q g).out.mass) *
            (fullContactAt (d.mesh.z 0) d.mesh.M v (SlotEnergy.indicator d.marked i.val l) /
              share d l)) ≤ markerSaving d p v (q g) sys) :
    EachStage (@Prior) := by
  intro K _ _ _ _ a c _ T _ _ m _ _ I J M _ _ _ D _ Z _ u _ st _ k
  refine ⟨0,fun _ _ => ⟨0,fun U _ _ sys q hc p hp v => ?_⟩⟩
  refine priorFromLeaves D p v (st k) U sys q hp hc ?_
  intro ε hε
  have hg : geometry D q := hc.2.1.1
  have lim := weightedLeaves D p v q hg
  filter_upwards [h D p v sys q hg,
    lim.eventually (lt_mem_nhds (sub_lt_self (leafHere D p v) hε))] with g bound near
  exact sub_le_iff_le_add.mp (le_trans (le_of_lt near) bound)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.leafRatio
#print axioms Erdos366.Skeleton.Neutral.weightedLeaves
#print axioms Erdos366.Skeleton.Neutral.priorOfWeighted
