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


open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
set_option maxHeartbeats 3000000
set_option maxRecDepth 14500
variable {β : Type} {k e : ℕ}
  (B : Board β E G k e) (s : Fin (k+1)) (a : Fin G) (j : Fin (G^2))

theorem growSingles1510 {T : Type} (N : ℕ) (D : Fin (N+1) → List T) (A : List T)
    (f : Fin N → T) (h : ∀ i : Fin N, D i.castSucc = [f i]) :
    grow D A N = A ++ (List.finRange N).map f := by
  suffices eq : ∀ m (hm : m ≤ N), grow D A m =
      A ++ List.ofFn (fun i : Fin m => f (i.castLE hm)) by
    simpa only [List.ofFn_eq_map,Fin.castLE_refl] using eq N le_rfl
  intro m
  induction m with
  | zero => intro; simp [grow]
  | succ m ih =>
    intro hm
    let i : Fin N := ⟨m,hm⟩
    rw [show grow D A (m+1) = _ from grow_next D A i.castSucc,h,show i.castSucc.val = m from rfl,
      ih (Nat.le_of_succ_le hm),List.ofFn_succ',List.concat_eq_append,← List.append_assoc]
    rfl

def sequence1510 := (List.finRange (count B s)).map (fun i => (serial B s).symm i.rev)

omit [IsGalois ℚ E] in
theorem seqSize1510 : (sequence1510 B s).length = count B s := by
  simp [sequence1510]

omit [IsGalois ℚ E] in
theorem seqDistinct1510 : (sequence1510 B s).Nodup := by
  refine (List.nodup_finRange _).map ?_
  intro i j h
  have hr := (serial B s).symm.injective h
  exact Fin.rev_injective hr

omit [IsGalois ℚ E] in
theorem additions1510 (A : Bands B) :
    grow (addition B s a j) A (count B s) =
      A ++ (sequence1510 B s).map (item B s a) := by
  rw [sequence1510,List.map_map]
  apply growSingles1510
  intro i
  have eq : index B s (some ((serial B s).symm i.rev)) = i.castSucc := by
    rw [index_some,Equiv.apply_symm_apply,Fin.rev_succ,Fin.rev_rev]
  rw [← eq,addition_one]
  rfl

omit [IsGalois ℚ E] in
theorem complete1510 (A : Bands B) :
    grow (addition B s a j) A (count B s + 1) =
      A ++ (sequence1510 B s).map (item B s a) ++ finish B s a j := by
  have h := grow_next (addition B s a j) A (Fin.last (count B s))
  rw [Fin.val_last,additions1510,← index_last,addition_last] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.growSingles1510
#print axioms Erdos366.Skeleton.Neutral.sequence1510
#print axioms Erdos366.Skeleton.Neutral.seqSize1510
#print axioms Erdos366.Skeleton.Neutral.seqDistinct1510
#print axioms Erdos366.Skeleton.Neutral.additions1510
#print axioms Erdos366.Skeleton.Neutral.complete1510
