import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

variable {α : Type}

/-- Existing intervals are read in their given order. Contact is allowed. -/
def Apart (lo w : α → ℝ) : ℝ → List α → Prop
  | _, [] => True
  | a, r::rs => a ≤ lo r ∧ Apart lo w (lo r + w r) rs

def Pattern (lo w : α → ℝ) (C : ℝ) (P : List α) : Prop :=
  Apart lo w 0 P ∧ ∀ r ∈ P, 0 < lo r ∧ 0 < w r ∧ lo r + w r ≤ C

def total (w : α → ℝ) (P : List α) := (P.map w).sum

/-- At each head, z is the length already occupied by the pattern. -/
def skips (lo w : α → ℝ) : ℝ → List α → List ℝ
  | _, [] => []
  | z, r::rs => (lo r-z)::skips lo w (z+w r) rs

/-- Right limit after all jumps at v. Equal consecutive cuts in a
pattern contribute both lengths. A boundary is never counted twice. -/
def dest (lo w : α → ℝ) : ℝ → List α → ℝ → ℝ
  | z, [], v => v+z
  | z, r::rs, v =>
    if lo r-z ≤ v then dest lo w (z+w r) rs v else v+z

variable {lo w : α → ℝ} {a z C : ℝ} {P : List α}

theorem skips_length (lo w : α → ℝ) (z : ℝ) (P : List α) :
    (skips lo w z P).length = P.length := by
  induction P generalizing z with
  | nil => rfl
  | cons r rs ih => rw [skips,List.length_cons,List.length_cons,ih]

theorem skips_low (h : Apart lo w a P) (z : ℝ) :
    ∀ v ∈ skips lo w z P, a-z ≤ v := by
  induction P generalizing z a with
  | nil => simp [skips]
  | cons r rs ih =>
    rw [skips]
    obtain ⟨h₁,h₂⟩ := h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | ht
    · linarith only [h₁]
    · linarith only [ih h₂ (z+w r) v ht,h₁]

theorem skips_high (h : ∀ r ∈ P, 0 < w r ∧ lo r+w r ≤ C) (hz : 0 ≤ z) :
    ∀ v ∈ skips lo w z P, v < C := by
  induction P generalizing z with
  | nil => simp [skips]
  | cons r rs ih =>
    obtain ⟨hw,he⟩ := h r List.mem_cons_self
    intro v hv
    rw [skips] at hv
    rcases List.mem_cons.mp hv with rfl | ht
    · linarith only [hw,he,hz]
    · exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) (by positivity) v ht

theorem interior (h : Pattern lo w C P) :
    ∀ v ∈ skips lo w 0 P, 0 < v ∧ v < C := by
  intro v hv
  refine ⟨?_,skips_high (fun r hr => (h.2 r hr).2) le_rfl v hv⟩
  cases P with
  | nil => simp [skips] at hv
  | cons r rs =>
    have head : Apart lo w (lo r) (r::rs) := ⟨le_rfl,h.1.2⟩
    linarith only [skips_low head 0 v hv,(h.2 r List.mem_cons_self).1]

end
end Erdos366.CommonCuts
