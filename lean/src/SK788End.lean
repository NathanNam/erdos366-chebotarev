import SK786End
import SK787End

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


open Finset Real Erdos366.Register Erdos366.A6
set_option maxHeartbeats 3100000
set_option maxRecDepth 24000
variable {k : ℕ} (s : Spacing.Data k) (t : Bands (Fin k))
    (v : Fin k → ℝ) (ha : ∀ i, t.a i = s.a i + v i) (hb : ∀ i, t.b i = s.b i + v i)

include ha hb

theorem adjusted788 {i j : Fin k} (h : i < j) :
    right787 s t i j + left787 s t j i =
    change778 (weighted786 (v j - v i)) (s.a j - s.b i) (s.m i) (s.m j) := by
  have hca := sub_pos.mpr ((t.width i).trans (t.sep h))
  have hcb := sub_pos.mpr (t.sep h)
  have hda := sub_pos.mpr (((t.width i).trans (t.sep h)).trans (t.width j))
  have hdb := sub_pos.mpr ((t.sep h).trans (t.width j))
  rw [right787,left787,log_div hdb.ne' hcb.ne',log_div hda.ne' hca.ne',
    log_div hda.ne' hdb.ne',log_div hca.ne' hcb.ne']
  simp only [change778,weighted786,Spacing.Data.m,ha,hb]
  ring_nf

theorem total788 :
    2*(s.P0 - debit785 s t) =
      ∑ i, ∑ j ∈ univ.filter (i < ·), (v j - v i)^2 *
        change778 (loss777 (v j-v i)) (s.a j-s.b i) (s.m i) (s.m j) := by
  have hm (i : Fin k) : t.m i = s.m i := by
    rw [Bands.m,ha,hb,Spacing.Data.m]
    ring
  have hclean (x y z : ℝ) : (x+y)-(x+z) = y-z := by ring
  rw [mul_sub,expand787 s t hm,Spacing.Data.P0,
    show (2:ℝ)*(1/2*(∑ i, s.m i * log (s.m i)) + 1/2*
      ∑ i, ∑ j ∈ univ.filter (i < ·), s.pair i j) =
      (∑ i, s.m i * log (s.m i)) + ∑ i, ∑ j ∈ univ.filter (i < ·), s.pair i j by ring,
    hclean,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have h := (mem_filter.mp hj).2
  rw [adjusted788 s t v ha hb h]
  exact interaction786 s h _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.adjusted788
#print axioms Erdos366.Skeleton.Neutral.total788
