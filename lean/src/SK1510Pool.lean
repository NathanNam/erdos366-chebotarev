import DE12Path
import SK1500End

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


open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width)
open Erdos366.SingleRuns

variable {β : Type} {k e : ℕ} (B : Board β E G k e)

def pool1510 (m : ℕ) : List (Pair β E × Erdos366.CommonCuts.Piece) :=
  B.J.flatMap (fun i =>
    (pool left width (B.P i) (cumulative B.P B.R i) e m).map (Prod.mk i))

omit [IsGalois ℚ E] in
theorem mem1510 (m : ℕ) (v : Pair β E × Erdos366.CommonCuts.Piece) :
    v ∈ pool1510 B m ↔ v ∈ active B.P (cumulative B.P B.R) e m := by
  rw [pool1510,List.mem_flatMap]
  constructor
  · rintro ⟨i,_,hv⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact hp
  · intro h
    exact ⟨v.1,B.all _,List.mem_map.mpr ⟨v.2,h,rfl⟩⟩

omit [IsGalois ℚ E] in
theorem nodup1510 (m : ℕ) (hm : m ≤ k) : (pool1510 B m).Nodup := by
  have hu := B.nd
  unfold pool1510
  generalize B.J = js at hu ⊢
  induction js with
  | nil => exact List.nodup_nil
  | cons i is ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp hu
    obtain ⟨W,hW⟩ := pool_prefix left width (B.P i) (cumulative B.P B.R i) e hm
    have hi := pool_distinct B i
    rw [hW] at hi
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_,ih nd,?_⟩
    · exact (List.nodup_append.mp hi).1.map (fun _ _ heq => congrArg Prod.snd heq)
    · intro a ha b hb hab
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,hj,hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb
      have hij : i = j := congrArg Prod.fst hab
      exact out (hij.symm ▸ hj)

omit [IsGalois ℚ E] in
theorem card1510 (s : Fin (k+1)) :
    (pool1510 B k).length = (pool1510 B s.val).length + Erdos366.SingleRuns.count B s := by
  have hs : s.val ≤ k := Nat.le_of_lt_succ s.isLt
  have hd : k*e = s.val*e + (k-s.val)*e := by
    rw [← Nat.add_mul,Nat.add_sub_of_le hs]
  unfold pool1510 Erdos366.SingleRuns.count
  generalize B.J = js
  induction js with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,ih]
    simp only [List.length_map,pool,List.length_append,(layers_spec _ B.he _).1,
      List.length_cons,hd]
    ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pool1510
#print axioms Erdos366.Skeleton.Neutral.mem1510
#print axioms Erdos366.Skeleton.Neutral.nodup1510
#print axioms Erdos366.Skeleton.Neutral.card1510
