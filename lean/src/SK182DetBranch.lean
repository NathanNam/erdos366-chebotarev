import SK182Original
import SK156Cells

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet
open Global366.RealLocal Erdos366.SourceLists
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8900

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (b : Stage d)

open Erdos366.Cells Erdos366.Leading
variable (v : FinPlace E) (e : E →+* ℂ_[v.resPrime])
  (g : Gal(E/ℚ)) {u : ℝ}

theorem detInactive182 (hu : 0 < u) (h : ¬ Nonempty (slot182 d v e g u)) :
    transformedDet d b g u = 1 := by
  have hz (i : P) : counts d.marked i g u = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hq
    exact h ⟨(old182 d v e g hu).symm ⟨i,hq⟩⟩
  have hs : Finset.univ.sup (fun i => counts d.marked i g u) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => (hz i).le)
  rw [transformedDet,RowSystem.multDet,hs]
  simp [hz]

/-- The support of the leading expression is the image of the live
tiles. Extend the sum to the whole Galois group by zero. -/
theorem detOriginal182 (F : Erdos366.SourceLists.Data v.resPrime E (Fintype.card (Coord n S)))
    (hu : 0 < u)
    (he : ∀ h : Gal(E/ℚ), Nonempty (slot182 d v e h u) →
      ‖branch182 v e h (sourceDet (tileFamily178 d v.resPrime)
        (tag (v := v) e (tileG182 d)) (tileQ182 d) (tilePos182 d b)
        (graphRows182 d b) F (branch182 v e h) u)‖ =
        ‖e (h (transformedDet d b h u))‖) :
    original (tileFamily178 d v.resPrime) (tag (v := v) e (tileG182 d))
      (tileQ182 d) (tilePos182 d b) (graphRows182 d b) F u =
    ∑ h : Gal(E/ℚ), -Real.log ‖e (h (transformedDet d b h u))‖ / u^2 := by
  let A := tileFamily178 d v.resPrime
  let G := tag (v := v) e (tileG182 d)
  let f := fun w => weight A G (tileQ182 d) (tilePos182 d b) (graphRows182 d b) F w u
  have hsub : Finset.univ.image G ⊆ Finset.univ.image (branch182 v e) := by
    intro w hw
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image_of_mem (branch182 v e) (Finset.mem_univ (tileG182 d j))
  change (∑ w ∈ Finset.univ.image G, f w) = _
  rw [Finset.sum_subset hsub, Finset.sum_image (injectBranch182 v e).injOn]
  · refine Finset.sum_congr rfl fun h _ => ?_
    by_cases h₀ : Nonempty (slot182 d v e h u)
    · exact (ite_eq_left h₀).trans (congrArg (fun x => -Real.log x/u^2) (he h h₀))
    · rw [detInactive182 d b v e h hu h₀, map_one, map_one, norm_one, Real.log_one, neg_zero,
        zero_div]
      exact ite_eq_right h₀
  · intro w _ hw
    apply ite_eq_right
    rintro ⟨j⟩
    exact hw (Finset.mem_image.mpr ⟨j.val,Finset.mem_univ _,j.property.2.1⟩)

open MeasureTheory

omit [IsGalois ℚ E] in
theorem detIncludedNorm182 (w : FinPlace E) (z : E) :
    ‖Erdos366.SplitDigits.incl w z‖ = w.abv z := by
  rw [Erdos366.SplitDigits.incl,RingHom.comp_apply,← PadicComplex.coe_eq]
  simp

theorem detIntegral182 (hD : d.Regular) (p : Nat.Primes) (w : PPlace E p.val)
    (F : Erdos366.SourceLists.Data w.val.resPrime E (Fintype.card (Coord n S)))
    (he : ∀ g : Gal(E/ℚ), ∀ u : ℝ, 0 < u →
      let ε := Erdos366.SplitDigits.incl w.val
      Nonempty (slot182 d w.val ε g u) →
      ‖branch182 w.val ε g (sourceDet (tileFamily178 d w.val.resPrime)
        (tag (v := w.val) ε (tileG182 d)) (tileQ182 d) (tilePos182 d b)
        (graphRows182 d b) F (branch182 w.val ε g) u)‖ =
        ‖ε (g (transformedDet d b g u))‖) :
    (∫ u in Set.Ioi (0:ℝ), original (tileFamily178 d w.val.resPrime)
      (tag (v := w.val) (Erdos366.SplitDigits.incl w.val) (tileG182 d))
      (tileQ182 d) (tilePos182 d b) (graphRows182 d b) F u) = graphNu d b p w := by
  have hi (h : Gal(E/ℚ)) (_ : h ∈ Finset.univ) : Integrable
      (fun x => -Real.log (w.val.abv (h (transformedDet d b h x))) / x^2)
      (volume.restrict (Set.Ioi (0:ℝ))) := by
    refine (Component.step_integral d.mesh
      (fun x => -Real.log (w.val.abv (h (transformedDet d b h x)))) ?_ ?_).1
    · intro m hm x hx
      rw [stage_det_on_cell d b hD h ⟨m,hm⟩ x hx p w]
    · intro x hx hx'
      simp [transformedOff d b h x hx hx']
  rw [graphNu,← integral_finsetSum _ hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (detOriginal182 d b w.val (Erdos366.SplitDigits.incl w.val) F hx
    (fun h => he h x hx)).trans (Finset.sum_congr rfl fun h _ => by
      rw [detIncludedNorm182])

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.detInactive182
#print axioms Erdos366.Skeleton.Neutral.detOriginal182
#print axioms Erdos366.Skeleton.Neutral.detIncludedNorm182
#print axioms Erdos366.Skeleton.Neutral.detIntegral182
