import SK1547Actual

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


open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.UniformStep (width)
open scoped BigOperators NumberField
set_option maxHeartbeats 8500000
set_option maxRecDepth 19000

variable {k e : ℕ} (B : Board L E G k e)

def fillers1575 := ∑ a : Fin G, ((commonFills1510 B a).map (fun z => width z.2)).sum

omit [IsGalois ℚ E] in
theorem allLeaves1575 (R : List (Entry L E)) :
    (∑ l, (R.map (mark1547 l)).sum) = (R.map width).sum := by
  induction R with
  | nil => simp
  | cons r R ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih,mark1547,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]

omit [IsGalois ℚ E] [Fintype L] in
theorem history1575 (s : Signs G k) (j : Picks G) (u : Fin (lengthOf B) → ℝ) :
    (((initial B s j G).map (Erdos366.Phases.shift u)).map width).sum =
      fillers1575 B + ∑ a : Fin G, ((original1511 B (s a)).map width).sum := by
  let F := fun n => ((initial B s j n).map (fun z => width z.2)).sum
  have h0 : F 0 = 0 := by simp [F,initial]
  have step (a : Fin G) : F (a.val+1) - F a.val =
      ((commonFills1510 B a).map (fun z => width z.2)).sum +
      ((original1511 B (s a)).map width).sum := by
    have he := ((install1510 B a s j).map (fun z => width z.2)).sum_eq
    rw [requestMap1511,List.map_append,List.map_append,List.sum_append,List.sum_append,
      List.map_map] at he
    dsimp only [F]
    rw [he]
    rw [add_left_comm,add_sub_cancel_left,add_comm]
    rfl
  have hsum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun a _ => step a)
  rw [Fin.sum_univ_eq_sum_range (fun n => F (n+1) - F n) G,Finset.sum_range_sub,
    h0,sub_zero,Finset.sum_add_distrib] at hsum
  have fixed : width ∘ Erdos366.Phases.shift (E:=E) (β:=L) u =
      (fun z => width z.2) := funext (Erdos366.Phases.width_shift u)
  rw [List.map_map,fixed]
  exact hsum

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fillers1575
#print axioms Erdos366.Skeleton.Neutral.allLeaves1575
#print axioms Erdos366.Skeleton.Neutral.history1575
