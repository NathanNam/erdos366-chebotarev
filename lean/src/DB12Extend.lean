import DB12Shared
import DB12Layers

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

variable {α : Type} {lo w : α → ℝ} {P : List α} {C : ℝ}

theorem after_skips {z v : ℝ} (past : ∀ u ∈ skips lo w z P, u ≤ v) :
    dest lo w z P v = v+z+total w P := by
  induction P generalizing z with
  | nil => simp [dest,total]
  | cons r rs ih =>
    rw [skips] at past
    rw [dest,ite_eq_left (past _ List.mem_cons_self),
      ih (fun u hu => past u (List.mem_cons_of_mem _ hu)),total,total,List.map_cons,List.sum_cons]
    ring

theorem straight_tail {U : List Piece} {a b : ℝ} (ok : Pattern lo w C P)
    (hi : C ≤ a) (tiles : Exact Prod.fst span U a b) (pos : ∀ t ∈ U, 0 < span t) :
    Exact (whereAt lo (dest lo w 0 P)) (lengthOf w) (U.map Sum.inr)
      (a+total w P) (b+total w P) := by
  induction U generalizing a with
  | nil =>
    change b = a at tiles
    subst b
    exact Eq.refl _
  | cons r rs ih =>
    obtain ⟨eq,h⟩ := tiles
    have hw := pos r List.mem_cons_self
    have ha := after_skips (lo:=lo) (w:=w) (P:=P) (z:=0) (v:=r.1)
      (fun u hu => ((interior ok u hu).2.le.trans hi).trans eq.ge)
    rw [List.map_cons,Exact]
    constructor
    · change dest lo w 0 P r.1 = _
      rw [ha,eq,add_zero]
    · change Exact _ _ _ (a+total w P+span r) _
      rw [show a+total w P+span r = a+span r+total w P by ring]
      exact ih (by linarith only [hi,hw]) h (fun t ht => pos t (List.mem_cons_of_mem _ ht))

theorem extend {U V : List Piece} {a b : ℝ} (ok : Pattern lo w C P) (hi : C ≤ a)
    (first : FitsOrder lo w (dest lo w 0 P) P U 0 (a+total w P))
    (tiles : Exact Prod.fst span V a b) (pos : ∀ t ∈ V, 0 < span t) :
    FitsOrder lo w (dest lo w 0 P) P (U++V) 0 (b+total w P) := by
  obtain ⟨order,perm,fit⟩ := first
  refine ⟨order ++ V.map Sum.inr,?_,exact_append fit (straight_tail ok hi tiles pos)⟩
  rw [stock,List.map_append,← List.append_assoc]
  exact perm.append (List.Perm.refl _)

end
end Erdos366.CommonCuts
