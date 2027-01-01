import DD12Schedule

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

variable {T : Type} {n : ℕ}

/-- Accumulate the given additions with no change to the initial
list. The list is held fixed after the last valid addition. -/
def grow (D : Fin n → List T) (A : List T) : ℕ → List T
  | 0 => A
  | m+1 => if h : m < n then grow D A m ++ D ⟨m,h⟩ else grow D A m

theorem grow_next (D : Fin n → List T) (A : List T) (m : Fin n) :
    grow D A (m.val+1) = grow D A m.val ++ D m := by
  rw [grow,dite_eq_left m.isLt]

theorem grow_origin {D : Fin n → List T} {A : List T} {m : ℕ} {r : T}
    (h : r ∈ grow D A m) : r ∈ A ∨ ∃ i : Fin n, i.val < m ∧ r ∈ D i := by
  induction m with
  | zero => exact Or.inl h
  | succ m ih =>
    have prev (p : r ∈ grow D A m) : r ∈ A ∨ ∃ i : Fin n, i.val < m+1 ∧ r ∈ D i := by
      rcases ih p with q|⟨i,l,q⟩
      · exact Or.inl q
      · exact Or.inr ⟨i,Nat.lt_succ_of_lt l,q⟩
    rw [grow] at h
    split at h
    next hm =>
      rcases List.mem_append.mp h with p|p
      · exact prev p
      · exact Or.inr ⟨⟨m,hm⟩,Nat.lt_succ_self m,p⟩
    next => exact prev h

variable (B : Board β E G k e) (s : Fin (k+1)) (a : Fin G)

variable (j : Fin (G^2)) (t : Fin (lengthOf B) → ℝ)
    {K : Type} (A : K → List (Raw (lengthOf B) β E))

def lists (m : ℕ) (u : K) :=
  (grow (addition B s a j) (A u) m).map (shift t)

theorem append_rule (d : Steps B s) :
    lists B s a j t A (d.val+1) =
      fun u => lists B s a j t A d.val u ++ translated B s a j t d := by
  funext u
  rw [lists,grow_next,List.map_append]
  rfl

/-- The packet-specific old prefixes can differ. Every intermediate
list produced here has the gap required by the comparison. -/
theorem level_gap {x : Fin (lengthOf B) → Fin (k+1) → ℝ}
    (place : Positions G (log G) B.R x t)
    {c : β → ℝ} (pos : ∀ l, 0 < c l) (small : ∀ l, |log (c l)| ≤ (G:ℝ)/2)
    (old : ∀ u, ∀ r ∈ A u, Local G r.2)
    (prior : ∀ u, ∀ r ∈ A u, owner G (budget B.J B.P e k) r.1 < a)
    (d : Steps B s) :
    Separate G c (lists B s a j t A d.val) (translated B s a j t d) := by
  unfold lists translated
  apply gap_install pos small place.2.1
  · intro u r hr
    rcases grow_origin hr with h|⟨i,_,h⟩
    · exact old u r h
    · exact (origin B s a j h).2
  · exact fun _ hr => (origin B s a j hr).2
  · intro u r hr b hb
    rcases grow_origin hr with h|⟨i,lt,h⟩
    · apply owner_lt
      rw [(origin B s a j hb).1]
      exact prior u r h
    · exact step_order B s a j lt h hb

/-- Supply the origin and locality hypotheses at a subsequent level. -/
theorem next_level (old : ∀ u, ∀ r ∈ A u, Local G r.2)
    (prior : ∀ u, ∀ r ∈ A u, owner G (budget B.J B.P e k) r.1 < a)
    {a' : Fin G} (lt : a < a') (m : ℕ)
    (u : K) (r : Raw (lengthOf B) β E) (h : r ∈ grow (addition B s a j) (A u) m) :
    Local G r.2 ∧ owner G (budget B.J B.P e k) r.1 < a' := by
  rcases grow_origin h with q|⟨i,_,q⟩
  · exact ⟨old u r q,lt_trans (prior u r q) lt⟩
  · have both := origin B s a j q
    exact ⟨both.2,by rw [both.1];exact lt⟩

end
end Erdos366.SingleRuns
