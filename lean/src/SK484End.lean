import SK469End
import SK386End
import SK387End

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


open WindowPrice Finset PowerPrice
variable {K X J : Type} [Field K] {E₀ : Env X} {N : ℕ}
  (P : Mux K E₀ J (Fin 2) N)

def fund484 (i : Fin 2) (j : Fin (N+1)) := P.weight i * Sensor.ratio (P.base i)^j.val
def spent484 (i : Fin 2) (j : Fin N) := P.weight i * Sensor.prob (P.base i) j.castSucc

theorem first484 (i) : fund484 P i 0 = P.weight i := by simp [fund484]
theorem pos484 (i j) : 0 < fund484 P i j :=
  mul_pos (P.weight_pos i) (pow_pos (Sensor.ratio_pos (P.base i)) _)
theorem paid484 (i j) : 0 < spent484 P i j :=
  mul_pos (P.weight_pos i) (Sensor.prob_pos _ _)
theorem split484 (i j) : spent484 P i j = fund484 P i j.castSucc - fund484 P i j.succ := by
  simp only [spent484,Sensor.prob,fund484,ite_eq_right (Fin.castSucc_ne_last j),
    Fin.val_castSucc,Fin.val_succ,pow_succ]
  ring

theorem sum484 (i) :
    (∑ j, spent484 P i j) + fund484 P i (Fin.last N) = P.weight i := by
  simp only [split484]
  rw [Finset.sum_sub_distrib]
  have he := (Fin.sum_univ_castSucc (fund484 P i)).symm.trans (Fin.sum_univ_succ (fund484 P i))
  rw [first484] at he
  linarith

def debit484 (A d : Fin N → ℝ) (i : Fin 2) :=
  ∑ j : Fin N, (spent484 P i j*Real.log (A j)+fund484 P i j.succ*Real.log (d j))/2

theorem column484 (i) (α : ℝ) (R : Fin 2 → Fin (N+1) → ℝ) (T A d y : Fin N → ℝ)
    (hA : ∀ j, 0 < A j) (hd : ∀ j, 0 < d j) (hy : ∀ j, 0 < y j)
    (hr : ∀ j : Fin N, R i j.castSucc = y j / Real.sqrt (spent484 P i j * A j))
    (hf : R i (Fin.last N) = 1/Real.sqrt (fund484 P i (Fin.last N)))
    (ht : ∀ j, T j = Real.sqrt (d j)) :
    P.weight i/2 + debit484 P A d i -
      charge439 P (center469 P α) R T i + P.weight i*lossRate α =
      sideTotal387 (fund484 P i) y α := by
  let m := fun j : Fin (N+1) => P.weight i * Sensor.prob (P.base i) j
  have hm (j) : 0 < m j := mul_pos (P.weight_pos i) (Sensor.prob_pos _ _)
  have hl : m (Fin.last N) = fund484 P i (Fin.last N) := by simp [m,Sensor.prob,fund484]
  have h := chain386 (fund484 P i) m (R i) T A d y α (pos484 P i) hm hl (split484 P i)
    hA hd hy hr hf ht
  rw [first484] at h
  rw [sideTotal387,first484]
  simp only [side387,← split484]
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fund484
#print axioms Erdos366.Skeleton.Neutral.spent484
#print axioms Erdos366.Skeleton.Neutral.first484
#print axioms Erdos366.Skeleton.Neutral.pos484
#print axioms Erdos366.Skeleton.Neutral.paid484
#print axioms Erdos366.Skeleton.Neutral.split484
#print axioms Erdos366.Skeleton.Neutral.sum484
#print axioms Erdos366.Skeleton.Neutral.debit484
#print axioms Erdos366.Skeleton.Neutral.column484
