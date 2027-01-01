import DD12History
import DD12Final
import CZ12Level

namespace Erdos366.SingleRuns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7200
open scoped Classical
open Filter Real NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.RunFactors (Closing Singles Slot)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits
variable {β E : Type} [Field E] [NumberField E] {G k e : ℕ}

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Cone.Proof
open Erdos366.ShadowGate Erdos366.QuotientTerm

variable (B : Board β E G k e) (s : Fin (k+1)) (a : Fin G)

variable (j : Fin (G^2)) (t : Fin (lengthOf B) → ℝ)
    {K : Type} (A : K → List (Raw (lengthOf B) β E))

/-- No completion is counted in any input list. -/
theorem before_count (u : K) (m : ℕ) (h : m ≤ count B s) :
    (grow (addition B s a j) (A u) m).length = (A u).length + m := by
  induction m with
  | zero => simp [grow]
  | succ m ih =>
    let d : Steps B s := ⟨m,by omega⟩
    have len : (addition B s a j d).length = 1 := by
      have small : d.val < count B s := h
      obtain ⟨w,hw⟩ := (index B s).surjective d
      cases w with
      | none =>
        rw [← hw,index_last,Fin.val_last] at small
        exact False.elim (Nat.lt_irrefl _ small)
      | some v => rw [← hw,addition_one,List.length_singleton]
    rw [grow,dite_eq_left d.isLt,List.length_append,ih (by omega),len,add_assoc]

def Safe (G : ℕ) (C V : ℝ) (r : Entry β E) :=
  r.height = marker G ∧ 1/C ≤ width r ∧ width r ≤ V

theorem safe_shift {V C : ℝ} {r : Raw (lengthOf B) β E}
    (h : Safe G C V r.2) : Safe G C V (shift t r) := by
  rw [Safe,width_shift]
  exact h

/-- Sufficient input bounds on the original markers. There are no
assumptions on the lists at intermediate steps. -/
structure Limits (C V : ℝ) : Prop where
  old : ∀ u, ∀ r ∈ A u, Local G r.2 ∧ owner G (budget B.J B.P e k) r.1 < a ∧ Safe G C V r.2
  room : ∀ u, ((A u).length:ℝ) + count B s ≤ C*G
  full : ∀ r ∈ finish B s a j, Safe G C V r.2
  nonempty : finish B s a j ≠ []
  cap : ((finish B s a j).length:ℝ) ≤ C*G
  single : 1 ≤ C*G

variable {C V : ℝ}

include t in
theorem raw_safe (limits : Limits B s a j A C V) (one : 1 ≤ C) (vtop : top k (log G) ≤ V)
    {d : Steps B s} {r : Raw (lengthOf B) β E} (hr : r ∈ addition B s a j d) :
    Safe G C V r.2 := by
  obtain ⟨w,rfl⟩ := (index B s).surjective d
  cases w with
  | none => rw [addition_last] at hr; exact limits.full _ hr
  | some w =>
    rw [addition_one,List.mem_singleton] at hr
    subst r
    have eq := (width_shift t (item B s a w)).symm.trans (item_width B s a t w)
    have cmp := (active_width B.good B.hc B.ok B.blank B.he (in_pool B s a w)).2
    refine ⟨rfl,?_,?_⟩
    · rw [eq]
      exact le_trans (one_div_le_one_div_of_le zero_lt_one one)
        (by rw [div_one];exact amount_ge B s w.1)
    · rw [eq,← span_eq B s a w]
      exact cmp.trans vtop

theorem layouts {x : Fin (lengthOf B) → Fin (k+1) → ℝ}
    (place : Positions G (log G) B.R x t) (limits : Limits B s a j A C V)
    (one : 1 ≤ C) (vtop : top k (log G) ≤ V)
    {c : β → ℝ} (pos : ∀ l, 0 < c l) (small : ∀ l, |log (c l)| ≤ (G:ℝ)/2)
    {tag : β → Sector} {tree : Tree β Unit}
    (mass : ∀ l, (tag l).mass ≤ (rootSector tree).mass * C)
    {n : ℕ} (poly : V ≤ C * log G ^ n)
    (ps : Steps B s → ℕ) (lp : ∀ d, log (ps d) ≤ V) (d : Steps B s) :
    Erdos366.RunFactors.Layout G C n tag tree c (ps d)
      (lists B s a j t A d.val) (translated B s a j t d) := by
  have old : ∀ u, ∀ r ∈ lists B s a j t A d.val u, Safe G C V r := by
    intro u r hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    apply safe_shift B t
    rcases grow_origin hb with h|⟨i,_,h⟩
    · exact (limits.old u _ h).2.2
    · exact raw_safe B s a j t A limits one vtop h
  have new : ∀ r ∈ translated B s a j t d, Safe G C V r := by
    intro r hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    exact safe_shift B t (raw_safe B s a j t A limits one vtop hb)
  have bounds : addition B s a j d ≠ [] ∧ ((addition B s a j d).length:ℝ) ≤ C*G := by
    obtain ⟨w,rfl⟩ := (index B s).surjective d
    cases w with
    | none => rw [addition_last];exact ⟨limits.nonempty,limits.cap⟩
    | some w => rw [addition_one];simpa using limits.single
  refine ⟨?_,fun u r h => (old u r h).1,level_gap B s a j t A place pos small
    (fun u r h => (limits.old u r h).1) (fun u r h => (limits.old u r h).2.1) d,
    fun r h => (new r h).1,?_,fun r _ => mass r.leaf,(lp d).trans poly,?_,
    fun _ r _ => mass r.leaf,fun u r h => (old u r h).2.2.trans poly,
    fun u r h => (old u r h).2.1,fun r h => lt_of_lt_of_le
      (one_div_pos.mpr (zero_lt_one.trans_le one)) (new r h).2.1⟩
  · intro eq; exact bounds.1 (List.map_eq_nil_iff.mp eq)
  · simpa only [translated,List.length_map] using bounds.2
  · intro u
    have le := Nat.le_of_lt_succ d.isLt
    rw [lists,List.length_map,before_count B s a j A u d.val le,Nat.cast_add]
    exact (add_le_add_right (Nat.cast_le.mpr le) _).trans (limits.room u)

end
end Erdos366.SingleRuns
