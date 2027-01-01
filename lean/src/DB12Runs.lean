import DB12Exact

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

variable {α : Type}

theorem exact_append {pos wid : α → ℝ} {L M : List α} {a b c : ℝ}
    (left : Exact pos wid L a b) (right : Exact pos wid M b c) :
    Exact pos wid (L++M) a c := by
  induction L generalizing a with
  | nil =>
    change b = a at left
    subst a
    exact right
  | cons r rs ih =>
    exact ⟨left.1,ih left.2⟩

theorem exact_total {pos wid : α → ℝ} {L : List α} {a b : ℝ}
    (h : Exact pos wid L a b) : total wid L = b-a := by
  induction L generalizing a with
  | nil => change b = a at h; simp [total,h]
  | cons r rs ih =>
    have t := ih h.2
    unfold total at t ⊢
    rw [List.map_cons,List.sum_cons,t]
    ring

/-- Emit n consecutive intervals, without sorting or deduplication. -/
def run (a w : ℝ) : ℕ → List Piece
  | 0 => []
  | j+1 => (a,a+w)::run (a+w) w j

theorem run_spec (a w : ℝ) (n : ℕ) :
    (run a w n).length = n ∧
    Exact Prod.fst span (run a w n) a (a+n*w) ∧
    ∀ r ∈ run a w n, span r = w := by
  induction n generalizing a with
  | zero => simp [run,Exact]
  | succ n ih =>
    obtain ⟨size,join,all⟩ := ih (a+w)
    have width : span (a,a+w) = w := by change a+w-a=w;ring
    rw [run,List.length_cons,size,Exact,width,Nat.cast_succ,
      show a+((n:ℝ)+1)*w = a+w+n*w by ring]
    refine ⟨rfl,⟨rfl,join⟩,?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|t
    · exact width
    · exact all r t

def step (D : ℕ → ℝ) (e i : ℕ) := (D (i+1)-D i) / e

theorem one_run (D : ℕ → ℝ) {e : ℕ} (he : 0 < e) (i : ℕ) :
    Exact Prod.fst span (run (D i) (step D e i) e) (D i) (D (i+1)) := by
  have a := (run_spec (D i) (step D e i) e).2.1
  have hz : (e:ℝ) ≠ 0 := by positivity
  rw [step,mul_div_cancel₀ _ hz,show D i+(D (i+1)-D i) = D (i+1) by ring] at a
  exact a

end
end Erdos366.CommonCuts
