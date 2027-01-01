import DB12Placement
import DA12Dimensions

namespace Erdos366.GroupOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
open NumberField
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts
open Erdos366.UniformStep (width)
variable {β E : Type} [Field E] [NumberField E] {G H : ℕ}
open Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.BatchGate Erdos366.RunFactors
open Erdos366.UniformStep (pad grain log_large Separate)
variable {C L : ℝ} {k e : ℕ}
  {P : Pair β E → Fin (k+1) → List (Entry β E)} {J : List (Pair β E)}
  {R : Circles k → ℝ} {m : Circles k → ℕ}

/-- The box bound also controls the sum of widths because interiors
do not overlap. -/
theorem room_sum {α : Type} {lo w : α → ℝ} {A : List α} {z : ℝ}
    (hz : z ≤ C) (h : Apart lo w z A) (bound : ∀ r ∈ A, lo r+w r ≤ C) :
    z + Erdos366.CommonCuts.total w A ≤ C := by
  induction A generalizing z with
  | nil => simpa [Erdos366.CommonCuts.total] using hz
  | cons r rs ih =>
    have tail := ih (bound r List.mem_cons_self) h.2
      (fun b hb => bound b (List.mem_cons_of_mem _ hb))
    rw [show Erdos366.CommonCuts.total w (r::rs) = w r + Erdos366.CommonCuts.total w rs by simp [Erdos366.CommonCuts.total]]
    linarith only [h.1,tail]

theorem pattern_total {α : Type} {lo w : α → ℝ} {A : List α}
    (hc : 0 ≤ C) (h : Pattern lo w C A) : 0 ≤ Erdos366.CommonCuts.total w A ∧ Erdos366.CommonCuts.total w A ≤ C := by
  constructor
  · apply List.sum_nonneg
    intro b hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    exact (h.2 r hr).2.1.le
  · simpa only [zero_add] using room_sum hc h.1 (fun r hr => (h.2 r hr).2.2)

/-- Cumulative lengths for symbols 0 through k. The continuation
after k is never used. -/
def cumulative (P : Pair β E → Fin (k+1) → List (Entry β E)) (R : Circles k → ℝ)
    (i : Pair β E) (g : ℕ) :=
  if hg : g < k+1 then R (some ⟨g,hg⟩) - Erdos366.CommonCuts.total width (P i ⟨g,hg⟩) else 0

theorem at_symbol (P : Pair β E → Fin (k+1) → List (Entry β E)) (R : Circles k → ℝ)
    (i : Pair β E) (s : Fin (k+1)) :
    cumulative P R i s.val = R (some s) - Erdos366.CommonCuts.total width (P i s) := by
  rw [cumulative,dite_eq_left s.isLt]

theorem balance (P : Pair β E → Fin (k+1) → List (Entry β E)) (R : Circles k → ℝ)
    (i : Pair β E) (s : Fin (k+1)) :
    cumulative P R i s.val + Erdos366.CommonCuts.total width (P i s) = R (some s) := by
  rw [at_symbol,sub_add_cancel]

end
end Erdos366.GroupOrder
