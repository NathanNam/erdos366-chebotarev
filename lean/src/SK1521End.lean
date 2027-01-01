import SK1511End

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


open Erdos366.RegisterGate Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width)
open Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
open Erdos366.Phases
open Erdos366.ShadowGate (marker)
open Real
set_option maxHeartbeats 2800000

variable {β : Type} {k e : ℕ} (B : Board β E G k e) (s : Fin (k+1))
  (a : Fin G) (j : Fin (G^2))

omit [IsGalois ℚ E] in
theorem finishFull1521 [Nonempty β] : finish B s a j ≠ [] := by
  let i : Pair β E := (Classical.choice (inferInstance : Nonempty β),1)
  let R := pool left width (B.P i) (cumulative B.P B.R i) e s.val
  have pos : 0 < R.length := by
    simp only [R,pool,Erdos366.CommonCuts.common,List.length_append,pieces_count]
    omega
  let z := R.get ⟨0,pos⟩
  have mem : (i,z) ∈ pool1510 B s.val :=
    (mem1510 B s.val _).mpr (List.get_mem R _)
  have hm : filler1510 B a (i,z) ∈ finish B s a j :=
    (cut1510 B s a j).mem_iff.mpr (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨_,mem,rfl⟩)))
  intro h
  rw [h] at hm
  exact List.not_mem_nil hm

omit [IsGalois ℚ E] in
theorem finishCost1521 :
    Erdos366.SingleRuns.count B s + (finish B s a j).length ≤ 2*budget B.J B.P e k := by
  have hp : (pool1510 B k).length ≤ budget B.J B.P e k :=
    inventory_length B.J B.P (cumulative B.P B.R) B.he k
  have hq : (original1511 B s).length ≤ budget B.J B.P e k := by
    unfold original1511 Erdos366.CommonCuts.budget
    generalize B.J = J
    induction J with
    | nil => exact Nat.le_refl 0
    | cons i J ih =>
      rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      have le : (B.P i s).length ≤ ∑ t, (B.P i t).length :=
        Finset.single_le_sum (f := fun t => (B.P i t).length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      exact Nat.add_le_add (le.trans (by omega)) ih
  rw [(cut1510 B s a j).length_eq,List.length_append,List.length_map,
    requestMap1511,List.length_map]
  have heq := card1510 B s
  omega

omit [IsGalois ℚ E] in
theorem caps1521 [Nonempty β] (C : ℝ)
    (big : 2*(budget B.J B.P e k : ℝ) ≤ C)
    (actual : ∀ i s, ∀ r ∈ B.P i s, r.height = marker G ∧ 1/C ≤ width r)
    (fill : ∀ i, ∀ b ∈ pool left width (B.P i) (cumulative B.P B.R i) e k, 1/C ≤ span b) :
    Caps B C := by
  refine ⟨?_,fun a s j => finishFull1521 B s a j,?_⟩
  · intro a s j r hr
    obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp hr
    rcases List.mem_append.mp mem with hm|hm <;> obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    · obtain ⟨ht,hw⟩ := actual i s p hp
      refine ⟨ht,hw,?_⟩
      obtain ⟨a₀,_,b₀⟩ := (B.ok i s).2 p hp
      obtain ⟨v,w⟩ := B.good.2.2.1 s
      change width p ≤ top k (log G)
      linarith only [v,w,B.good.1,Nat.cast_nonneg (α:=ℝ) e,a₀,b₀]
    · have h₁ : (i,p) ∈ active B.P (cumulative B.P B.R) e s.val := hp
      have h₂ := active_mono (Nat.le_of_lt_succ s.isLt) h₁
      obtain ⟨pos,hi⟩ := active_width B.good B.hc B.ok B.blank B.he h₂
      refine ⟨rfl,?_,?_⟩
      · change 1/C ≤ width (filler i (marker G) (height_ok G) p)
        rw [filler_width _ _ pos]
        exact fill i p h₂
      · change width (filler i (marker G) (height_ok G) p) ≤ _
        rw [filler_width _ _ pos]
        exact hi
  · intro a s j
    apply le_trans _ big
    exact_mod_cast finishCost1521 B s a j

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.finishFull1521
#print axioms Erdos366.Skeleton.Neutral.finishCost1521
#print axioms Erdos366.Skeleton.Neutral.caps1521
