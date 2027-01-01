import SK1510Pool
import SK1510Prefix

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

def scheduled1510 := (sequence1510 B s).map (member B s a) ++ pool1510 B s.val

omit [IsGalois ℚ E] in
theorem inject1510 : Function.Injective (member B s a)  := by
  intro i j h
  have hp : position B s a i = position B s a j := by unfold position; rw [h]
  apply (serial B s).injective
  apply Fin.ext
  exact Nat.add_left_cancel ((pos_eq B s a i).symm.trans
    ((congrArg Fin.val hp).trans (pos_eq B s a j)))

omit [IsGalois ℚ E] in
theorem cover1510 : (scheduled1510 B s a).Perm (pool1510 B k) := by
  have h : (scheduled1510 B s a).Nodup := by
    refine ((seqDistinct1510 B s).map (inject1510 B s a)).append
      (nodup1510 B s.val (by omega)) ?_
    intro v hv hh
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact omitted B s a i ((mem1510 B s.val _).mp hh)
  have hh := nodup1510 B k le_rfl
  have eq : (scheduled1510 B s a).toFinset = (pool1510 B k).toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      apply List.mem_toFinset.mpr
      apply (mem1510 B k v).mpr
      rcases List.mem_append.mp (List.mem_toFinset.mp hv) with hm|hm
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
        exact in_pool B s a i
      · exact active_mono (show s.val ≤ k by omega) ((mem1510 B s.val v).mp hm)
    · rw [List.toFinset_card_of_nodup h,List.toFinset_card_of_nodup hh,card1510 B s,
        scheduled1510,List.length_append,List.length_map,seqSize1510,Nat.add_comm]
  apply (List.perm_ext_iff_of_nodup h hh).mpr
  intro v
  rw [← List.mem_toFinset,eq,List.mem_toFinset]

def filler1510 (b : Pair β E × Erdos366.CommonCuts.Piece) : Erdos366.Phases.Raw (lengthOf B) β E :=
  (slot B.J B.P (cumulative B.P B.R) e k a b, filler b.1 (marker G) (height_ok G) b.2)

def requested1510 : Bands B :=
  B.J.flatMap fun i => (B.P i s).map (Prod.mk (candidate (budget B.J B.P e k) a j))

omit [IsGalois ℚ E] in
theorem cut1510 :
    (finish B s a j).Perm
      (requested1510 B s a j ++ (pool1510 B s.val).map (filler1510 B a)) := by
  let f := fun i => (B.P i s).map (Prod.mk (candidate (budget B.J B.P e k) a j))
  let g := fun i => (pool left width (B.P i) (cumulative B.P B.R i) e s.val).map
    (fun p => filler1510 B a (i,p))
  have h := (List.flatMap_append_perm B.J f g).symm
  simp only [pool1510,List.map_flatMap,List.map_map]
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scheduled1510
#print axioms Erdos366.Skeleton.Neutral.inject1510
#print axioms Erdos366.Skeleton.Neutral.cover1510
#print axioms Erdos366.Skeleton.Neutral.filler1510
#print axioms Erdos366.Skeleton.Neutral.requested1510
#print axioms Erdos366.Skeleton.Neutral.cut1510
