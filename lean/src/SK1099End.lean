import SK1098End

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


open Real Finset
set_option maxHeartbeats 630000
variable {N : ℕ} {t S F α : ℝ}

theorem low1099 (hS : 0 ≤ S) (hF : α ≤ F) (k : Fin (N+1)) :
    -shift1081 t S N F ≤ clock967 t S k - α := by
  have hk : (k.val:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  unfold shift1081 clock967
  linarith only [hF,mul_le_mul_of_nonneg_right hk hS,le_max_right t ((N:ℝ)*S + F)]

theorem bottom1099 (hS : 0 ≤ S) (ha : 0 ≤ α) (hF : α ≤ F)
    {D : Type} (h : Fin N → D → ℝ)
    (hh : ∀ k i, |h k i - clock967 t S k.castSucc| ≤ α) (i : D) :
    let a := clock967 (N:=N) t S
    (∀ k, -shift1081 t S N F ≤ a k - α) ∧
    ∀ k, -shift1081 t S N F ≤ height961 h a k i := by
  intro a
  have hv := low1099 (N:=N) (t:=t) hS hF
  refine ⟨hv,?_⟩
  intro k
  cases k using Fin.lastCases with
  | last =>
    simp only [height961,Fin.lastCases_last]
    exact (hv (Fin.last N)).trans (sub_le_self _ ha)
  | cast k =>
    simp only [height961,Fin.lastCases_castSucc]
    exact (hv k.castSucc).trans (by linarith only [(abs_le.mp (hh k i)).1])

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.low1099
#print axioms Erdos366.Skeleton.Neutral.bottom1099
