import DD12Runs
import DD12Exact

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

variable (B : Board β E G k e) (s : Fin (k+1)) (a : Fin G)

variable (j : Fin (G^2))

abbrev Steps := Fin (count B s + 1)

def finish : List (Raw (lengthOf B) β E) :=
  entries B.J B.P (cumulative B.P B.R) e k Fin.val a j s
    (fun _ => marker G) (fun _ => height_ok G)

/-- No frequency choices are made here. Both kinds of addition use
the original entries and the same previously selected translations. -/
def addition (d : Steps B s) : List (Raw (lengthOf B) β E) :=
  match (index B s).symm d with
  | none => finish B s a j
  | some v => [item B s a v]

theorem addition_last :
    addition B s a j (index B s none) = finish B s a j := by
  rw [addition,Equiv.symm_apply_apply]

theorem addition_one (v : Label B s) :
    addition B s a j (index B s (some v)) = [item B s a v] := by
  rw [addition,Equiv.symm_apply_apply]

theorem origin {r : Raw (lengthOf B) β E} {d : Steps B s}
    (hr : r ∈ addition B s a j d) :
    owner G (budget B.J B.P e k) r.1 = a ∧ Local G r.2 := by
  obtain ⟨u,rfl⟩ := (index B s).surjective d
  cases u with
  | none =>
    rw [addition_last,finish] at hr
    exact ⟨owner_entry hr, entries_local B.good B.hc B.ok B.blank B.he hr⟩
  | some v =>
    rw [addition_one,List.mem_singleton] at hr
    subst r
    exact ⟨owner_mark _ _ _,item_local B s a v⟩

/-- Later steps occupy strictly lower slots than all earlier steps.
No order is imposed among entries of the one completion. -/
theorem step_order {u v : Steps B s} (lt : u < v)
    {r b : Raw (lengthOf B) β E} (hr : r ∈ addition B s a j u)
    (hb : b ∈ addition B s a j v) : b.1 < r.1 := by
  obtain ⟨p,rfl⟩ := (index B s).surjective u
  obtain ⟨q,rfl⟩ := (index B s).surjective v
  cases p with
  | none =>
    rw [index_last] at lt
    exact False.elim ((not_lt_of_ge (Fin.le_last _)) lt)
  | some w =>
    rw [addition_one,List.mem_singleton] at hr
    subst r
    cases q with
    | none =>
      rw [addition_last,finish] at hb
      exact entry_before B.all B.he (Nat.le_of_lt_succ s.isLt)
        (in_pool B s a w) (omitted B s a w) hb
    | some z =>
      rw [addition_one,List.mem_singleton] at hb
      subst b
      exact descending B s a lt

def translated (t : Fin (lengthOf B) → ℝ) (d : Steps B s) :=
  (addition B s a j d).map (shift t)

def prime (p : ℕ) (q : Block B s → ℕ) (d : Steps B s) :=
  match (index B s).symm d with
  | none => p
  | some v => q v.1

theorem prime_last (p : ℕ) (q : Block B s → ℕ) : prime B s p q (index B s none) = p := by
  rw [prime,Equiv.symm_apply_apply]

theorem prime_one (p : ℕ) (q : Block B s → ℕ) (v : Label B s) :
    prime B s p q (index B s (some v)) = q v.1 := by
  rw [prime,Equiv.symm_apply_apply]

end
end Erdos366.SingleRuns
