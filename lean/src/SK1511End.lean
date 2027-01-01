import SK1511Old
import SK1511Encode
import SK1511Distinct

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


open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
set_option maxHeartbeats 3000000
set_option maxRecDepth 14500
variable {β : Type} {k e : ℕ}
  (B : Board β E G k e) (s : Fin (k+1)) (a : Fin G) (j : Fin (G^2))

variable (signs : Signs G k) (picks : Picks G)
  (t : Fin (lengthOf B) → ℝ) {C : ℝ}


omit [IsGalois ℚ E] in
theorem oldFacts1511 (hc : 1 ≤ C) (cap : Caps B C) :
    ∀ z ∈ oldRaw1511 B a signs picks, Local G z.2 ∧
      Safe G C (top k (Real.log G)) z.2 := by
  intro z hz
  have mem : z ∈ initial B signs picks (a.val+1) :=
    (install1510 B a signs picks).mem_iff.mpr (List.mem_append.mpr (.inr hz))
  have h := (before_level B signs picks 0 hc cap (a.val+1) a.isLt).2 z mem
  exact ⟨h.1,h.2.2⟩

omit [IsGalois ℚ E] in
theorem oldLabels1511 (hc : 1 ≤ C) (cap : Caps B C) (nd : distinct1511 B)
    (gap : ∀ i j, i < j → t i + 4*(G:ℝ) < t j) :
    ∃ U : Labels E β, ((oldRaw1511 B a signs picks).map (Erdos366.Phases.shift t)).Perm
      (list1502 G 1 one_pos U) := by
  have h := oldFacts1511 B a signs picks hc cap
  have hn := oldNd1511 B a signs picks hc cap (historyNd1511 B signs picks hc cap nd _ a.isLt.le)
  refine encode1511 _ (nodupShift1511 t gap _ hn (fun r hr => (h r hr).1)) ?_ ?_
  · intro r hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    exact (h z hz).2.1
  · intro r hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    rw [width_shift]
    exact lt_of_lt_of_le (one_div_pos.mpr (zero_lt_one.trans_le hc)) (h z hz).2.2.1

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldFacts1511
#print axioms Erdos366.Skeleton.Neutral.oldLabels1511
