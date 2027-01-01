import SK333Tel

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


open Finset
variable {N : ℕ}

def before385 (d : Fin (N+1) → ℝ) (j : Fin (N+1)) := ∑ i ∈ Finset.Iic j, d i

theorem next385 (d : Fin (N+1) → ℝ) (i : Fin N) :
    before385 d i.succ = d i.succ + before385 d i.castSucc := by
  have hn : i.succ ∉ Finset.Iic i.castSucc := by
    rw [mem_Iic]
    exact Nat.not_succ_le_self i.val
  rw [before385,rangeStep287,sum_insert hn]
  rfl

theorem first385 (d : Fin (N+1) → ℝ) : before385 d 0 = d 0 := by
  have hz : Finset.Iic (0 : Fin (N+1)) = {0} := by
    ext i
    rw [mem_Iic,mem_singleton,Fin.ext_iff]
    change i.val ≤ 0 ↔ i.val = 0
    omega
  rw [before385,hz,sum_singleton]

theorem byEdge385 (m W d : Fin (N+1) → ℝ)
    (hl : m (Fin.last N) = W (Fin.last N))
    (hm : ∀ i : Fin N, m i.castSucc = W i.castSucc - W i.succ) :
    ∑ i, m i * before385 d i = ∑ i, W i * d i := by
  have hi := (Fin.sum_univ_succ (fun i : Fin (N+1) => W i * before385 d i)).symm.trans
    (Fin.sum_univ_castSucc (fun i : Fin (N+1) => W i * before385 d i))
  simp only [next385,first385,mul_add,sum_add_distrib] at hi
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun i => W i * d i),hl]
  simp only [hm,sub_mul,sum_sub_distrib]
  linarith

theorem geometric385 (B : Band) (w : ℝ) (d : Fin (N+1) → ℝ) :
    w * ∑ i, Sensor.prob B i * before385 d i =
      ∑ i, w * Sensor.ratio B ^ i.val * d i := by
  rw [Finset.mul_sum]
  simp only [← mul_assoc]
  apply byEdge385
  · simp [Sensor.prob]
  · intro i
    rw [Sensor.prob,ite_eq_right (Fin.castSucc_ne_last i),Fin.val_castSucc,Fin.val_succ,pow_succ]
    ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.before385
#print axioms Erdos366.Skeleton.Neutral.next385
#print axioms Erdos366.Skeleton.Neutral.first385
#print axioms Erdos366.Skeleton.Neutral.byEdge385
#print axioms Erdos366.Skeleton.Neutral.geometric385
