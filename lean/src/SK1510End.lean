import SK1510Split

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

def commonFills1510 := (pool1510 B k).map (filler1510 B a)

omit [IsGalois ℚ E] in
theorem splitLevel1510 (A : Bands B) :
    (endList B (fun _ => s) (fun _ => j) a A).Perm
      (requested1510 B s a j ++ (A ++ commonFills1510 B a)) := by
  let x := (sequence1510 B s).map (item B s a)
  let y := (pool1510 B s.val).map (filler1510 B a)
  let r := requested1510 B s a j
  have h : (x ++ y).Perm (commonFills1510 B a) := by
    have h' := (cover1510 B s a).map (filler1510 B a)
    rw [scheduled1510,List.map_append,List.map_map] at h'
    exact h'
  change (grow (addition B s a j) A (count B s + 1)).Perm _
  rw [complete1510]
  refine ((cut1510 B s a j).append_left (A ++ x)).trans ?_
  change ((A ++ x) ++ (r ++ y)).Perm (r ++ (A ++ commonFills1510 B a))
  rw [← List.append_assoc]
  refine ((show ((A ++ x) ++ r).Perm (r ++ (A ++ x)) from List.perm_append_comm).append_right y).trans ?_
  rw [List.append_assoc,List.append_assoc]
  exact (h.append_left A).append_left r

omit [IsGalois ℚ E] in
theorem install1510 (u : Signs G k) (v : Picks G) :
    (initial B u v (a.val+1)).Perm
      (requested1510 B (u a) a (v a) ++ (initial B u v a.val ++ commonFills1510 B a)) := by
  rw [Erdos366.Paths.install]
  exact splitLevel1510 B (u a) a (v a) _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.commonFills1510
#print axioms Erdos366.Skeleton.Neutral.splitLevel1510
#print axioms Erdos366.Skeleton.Neutral.install1510
