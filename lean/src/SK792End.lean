import SK791End
import SK783End
import SK788End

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


open Finset Erdos366.Register
set_option maxHeartbeats 3700000
set_option maxRecDepth 22000
variable {h : ℕ} (s : Spacing.Data (h+1)) (d : Fin h → ℝ)

theorem loss792 (hd : ∀ m, 0 < d m) :
    2 * (s.P0 - debit785 s (spaced790 s d hd)) ≤
    ∑ m, ∑ n, d m * d n / (|x789 s n - x789 s m| + span775 d m n) := by
  obtain ⟨_,hz,hx⟩ := compression789 s
  rw [total788 s (spaced790 s d hd) (shift790 s d) (fun _ => rfl) (fun _ => rfl)]
  refine le_trans (le_of_eq ?_) (lossBound783 s.a s.b (cut789 s) d (x789 s)
    (fun i => (s.width i).le) (fun _ _ hij => order784 s hij) hd hx hz)
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rw [ite_eq_left hij,insert791 s d hij.le]
    rfl
  · rw [ite_eq_right hij,loss783]
    simp only [none791 s d (le_of_not_gt hij),zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.loss792
