import SK1575End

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
set_option maxHeartbeats 620000
set_option maxRecDepth 17000

variable {k e : ℕ} (B : Board L E G k e)

def fills1679 (m : ℕ) := ∑ a : Fin G,
  if a.val < m then ((commonFills1510 B a).map (fun z => width z.2)).sum else 0

omit [IsGalois ℚ E] [Fintype L] in
theorem history1679 (s : Signs G k) (j : Picks G) (u : Fin (lengthOf B) → ℝ)
    (m : ℕ) (hm : m ≤ G) :
    (((initial B s j m).map (Erdos366.Phases.shift u)).map width).sum =
      fills1679 B m + ∑ a : Fin G,
        if a.val < m then ((original1511 B (s a)).map width).sum else 0 := by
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
  let P := fun n => F (min n m)
  have trunc (a : Fin G) : P (a.val+1) - P a.val =
      (if a.val < m then ((commonFills1510 B a).map (fun z => width z.2)).sum else 0) +
      (if a.val < m then ((original1511 B (s a)).map width).sum else 0) := by
    by_cases h : a.val < m
    · simp only [P,min_eq_left (show a.val+1 ≤ m from h),min_eq_left h.le,ite_eq_left h]
      exact step a
    · have lo := le_of_not_gt h
      simp only [P,min_eq_right (show m ≤ a.val+1 by omega),min_eq_right lo,
        ite_eq_right h,sub_self,zero_add]
  have hsum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun a _ => trunc a)
  have hz : P 0 = 0 := by simp [P,h0]
  have he : P G = F m := by simp only [P,min_eq_right hm]
  rw [Fin.sum_univ_eq_sum_range (fun n => P (n+1) - P n) G,Finset.sum_range_sub,
    he,hz,sub_zero,Finset.sum_add_distrib] at hsum
  have fixed : width ∘ Erdos366.Phases.shift (E:=E) (β:=L) u =
      (fun z => width z.2) := funext (Erdos366.Phases.width_shift u)
  rw [List.map_map,fixed]
  exact hsum

theorem putSum1679 {β : Type} (j : Fin G) (u : Fin (G-1) → β) (b : β) (h : β → ℝ) :
    (∑ i : Fin G, if i.val < j.val+1 then h (put1509 j.val u b i) else 0) =
      (∑ k : Fin (G-1), if k.val < j.val then h (u k) else 0) + h b := by
  let mass := fun k : Fin (G-1) => if k.val < j.val then h (u k) else 0
  trans ∑ i, put1509 j.val mass (h b) i
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases lo : i.val < j.val
    · have hi : i.val < G-1 := by omega
      simp only [put1509,ite_eq_left (show i.val < j.val+1 by omega),ite_eq_left lo,
        dite_eq_left hi,mass]
    by_cases atj : i.val = j.val
    · simp only [put1509,ite_eq_left (show i.val < j.val+1 by omega),ite_eq_right lo,
        ite_eq_left atj]
    have hi : i.val-1 < G-1 := by omega
    simp only [put1509,ite_eq_right (show ¬i.val < j.val+1 by omega),ite_eq_right lo,
      ite_eq_right atj,dite_eq_left hi,mass,ite_eq_right (show ¬i.val-1 < j.val by omega)]
  exact putSum1509 j mass (h b) id

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fills1679
#print axioms Erdos366.Skeleton.Neutral.history1679
#print axioms Erdos366.Skeleton.Neutral.putSum1679
