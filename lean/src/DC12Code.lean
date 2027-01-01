import DC12Later

namespace Erdos366.GroupOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
variable {ι : Type} {J : List ι} {i j : ι} {f u : ι → ℕ} {e k n q r : ℕ}

def cutoff (J : List ι) (f : ι → ℕ) (e n : ℕ) := space J f + n*stride J e

/-- The reserve f is independent of periods. The actual first group
has u positions. All pairs of that group precede each later run. -/
def code (J : List ι) (f u : ι → ℕ) (e : ℕ) (i : ι) (q : ℕ) :=
  if q < u i then addr J f i q else space J f + later J e i (q-u i)

theorem code_iff (hi : i ∈ J) (he : 0 < e) (hu : u i ≤ f i) :
    code J f u e i q < cutoff J f e n ↔ q < u i + n*e := by
  rw [code,cutoff]
  by_cases a : q < u i
  · rw [ite_eq_left a]
    have h := addr_lt hi (a.trans_le hu)
    omega
  · rw [ite_eq_right a,Nat.add_lt_add_iff_left,later_iff hi he]
    omega

theorem code_eq (hi : i ∈ J) (hj : j ∈ J) (he : 0 < e) (hu : ∀ t, u t ≤ f t)
    (eq : code J f u e i q = code J f u e j r) : i = j ∧ q = r := by
  rw [code,code] at eq
  by_cases x : q < u i <;> by_cases y : r < u j
  · rw [ite_eq_left x,ite_eq_left y] at eq
    exact addr_eq hi hj (x.trans_le (hu i)) (y.trans_le (hu j)) eq
  · rw [ite_eq_left x,ite_eq_right y] at eq
    have h := addr_lt hi (x.trans_le (hu i))
    omega
  · rw [ite_eq_right x,ite_eq_left y] at eq
    have h := addr_lt hj (y.trans_le (hu j))
    omega
  · rw [ite_eq_right x,ite_eq_right y] at eq
    obtain ⟨a,b⟩ := later_eq hi hj he (Nat.add_left_cancel eq)
    subst j
    exact ⟨rfl,by omega⟩

theorem code_run (J : List ι) (f u : ι → ℕ) (i : ι) (g : ℕ) (hr : r < e) :
    code J f u e i (u i + g*e + r) = cutoff J f e g + offset (fun _ => e) i J + r := by
  rw [code,ite_eq_right (by omega),add_assoc,Nat.add_sub_cancel_left,
    later_run J i g hr,cutoff]
  omega

end
end Erdos366.GroupOrder
