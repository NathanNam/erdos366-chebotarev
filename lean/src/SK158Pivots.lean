import SK158Head
import SK158Rank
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

/-- Apply last-pivot counting in the actual column order of the pure test. -/
theorem stagePivots (hp : padded d b) (ho : ordered d b) (g : Gal(E/ℚ)) {u : ℝ}
    (hu : 0 < u) {k : ℕ} (hk : 0 < k) (h : Option S) :
    ((pivots (pureLayer d b.rows b.yOrd g u k)).filter
      (fun j => block (b.yOrd.symm j) = h)).card =
      Fintype.card {i : Live d g u k // block i.val = h} := by
  have hc (i j : Fin (Fintype.card (Coord n S)))
      (hij : d.form.priority (block (b.yOrd.symm i)) < d.form.priority (block (b.yOrd.symm j))) :
      i < j := by
    simpa only [Equiv.apply_symm_apply] using ho.1 (b.yOrd.symm i) (b.yOrd.symm j) hij
  have H := blockPivotCard (pureLayer d b.rows b.yOrd g u k) (stageRow d b g u k)
    (fun i => block i.val) (fun j => block (b.yOrd.symm j))
    d.form.priority d.form.unique hc (stageRow_span d b hp g hu hk)
    (fun i j hij => d.form.later g u hu i.val (hk.trans_le i.property) _ hij)
    (stageRow_free d b g hu hk) h
  refine Eq.trans ?_ (H.trans ?_)
  · apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter]
  · exact congrArg (@Fintype.card {i : Live d g u k // block i.val = h}) (Subsingleton.elim _ _)

/-- Each last pivot in a fixed block carries the same log length. -/
theorem pivotWeight (hp : padded d b) (ho : ordered d b) (g : Gal(E/ℚ)) {u : ℝ}
    (hu : 0 < u) {k : ℕ} (hk : 0 < k) (h : Option S) (c : ℝ) :
    (∑ j : Coord n S with block j = h,
      if b.yOrd j ∈ pivots (pureLayer d b.rows b.yOrd g u k) then c else 0) =
    (Fintype.card {i : Live d g u k // block i.val = h} : ℝ) * c := by
  rw [← stagePivots d b hp ho g hu hk h, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter, Finset.sum_filter]
  let Q := pivots (pureLayer d b.rows b.yOrd g u k)
  have hv : Q = univ.filter (fun j => j ∈ Q) := by ext; simp
  change _ = ∑ j ∈ Q, if block (b.yOrd.symm j) = h then c else 0
  conv_rhs => rw [hv,Finset.sum_filter]
  refine Fintype.sum_equiv b.yOrd _ _ fun j => ?_
  simp only [Equiv.symm_apply_apply,Q]
  split_ifs <;> rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.stagePivots
#print axioms Erdos366.Skeleton.Neutral.pivotWeight
