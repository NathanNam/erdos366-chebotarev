import SK790End
import SK781End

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
set_option maxHeartbeats 2500000
set_option maxRecDepth 19000
variable {h : ℕ} (s : Spacing.Data (h+1)) (d : Fin h → ℝ)

theorem locate791 (i j : Fin (h+1)) (m : Fin h) :
    s.b i ≤ cut789 s m ∧ cut789 s m ≤ s.a j ↔ i ≤ m.castSucc ∧ m.castSucc < j := by
  unfold cut789
  rw [(strict790 s).le_iff_le]
  exact and_congr_right fun _ => ⟨fun e => (strict790 s).lt_iff_lt.mp (e.trans_lt (s.width _)),
    fun e => order784 s e⟩

theorem insert791 {i j : Fin (h+1)} (hij : i ≤ j) :
    shift790 s d j - shift790 s d i = extra781 (cut789 s) d (s.b i) (s.a j) := by
  rw [shift790,shift790,sub_sub_sub_cancel_right,pad789,pad789,← sum_sub_distrib,
    extra781,cuts781,sum_filter]
  refine sum_congr rfl fun m _ => ?_
  simp only [locate791]
  split_ifs <;> first | ring1 | omega

theorem none791 {i j : Fin (h+1)} (hij : j ≤ i) :
    extra781 (cut789 s) d (s.b i) (s.a j) = 0 := by
  simp only [extra781,cuts781,sum_filter,locate791]
  exact sum_eq_zero fun m _ => ite_eq_right fun hm => (not_lt_of_ge hij) (hm.1.trans_lt hm.2)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.locate791
#print axioms Erdos366.Skeleton.Neutral.insert791
#print axioms Erdos366.Skeleton.Neutral.none791
