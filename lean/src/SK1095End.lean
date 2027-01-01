import SK1092End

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
set_option maxHeartbeats 700000

variable {X B : Type} [Field B] {N : ℕ}
    (V : Fin (N+1) → B) (y : Fin (N+1) → X → B)

def input1095 (x : X) :=
  ∑ k : Fin (N+1), (∏ i ∈ Iic k, V i) * y k x

theorem recover1095 (x x' : X) (he : ∀ k, y k x = y k x') :
    input1095 V y x = input1095 V y x' := by
  unfold input1095
  exact sum_congr rfl fun k _ => by rw [he k]

theorem typed1095 {A : Env X} {I : Sector} (ht : ∀ k, A.Typed I (y k)) :
    A.Typed I (input1095 V y) :=
  fun x x' e => recover1095 V y x x' (fun k => ht k e)

theorem score1095 (p : PriceAt B) {d b : ℝ}
    (hv : p.av (V 0) ≤ exp (-(d/b)))
    (hV : ∀ i : Fin N, p.av (V i.succ) ≤ 1)
    (hy : ∀ k x, p.av (y k x) ≤ 1) (x : X) :
    p.av (input1095 V y x) ≤ exp (-(d/b)) := by
  refine sum_induction _ (fun z => p.av z ≤ exp (-(d/b)))
    (fun _ _ a c => (p.ultra ..).trans (max_le a c)) (by rw [map_zero]; positivity) ?_
  intro k _
  rw [map_mul]
  refine (mul_le_of_le_one_right (p.av.nonneg _) (hy k x)).trans ?_
  rw [← mul_prod_erase (Iic k) V (show 0 ∈ Iic k from mem_Iic.mpr (Fin.zero_le _)),map_mul]
  refine (mul_le_of_le_one_right (p.av.nonneg _) ?_).trans hv
  rw [map_prod]
  refine prod_le_one₀ (fun i _ => p.av.nonneg _) ?_
  intro i hi
  cases i using Fin.cases with
  | zero => exact ((mem_erase.mp hi).1 rfl).elim
  | succ i => exact hV i

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.input1095
#print axioms Erdos366.Skeleton.Neutral.recover1095
#print axioms Erdos366.Skeleton.Neutral.typed1095
#print axioms Erdos366.Skeleton.Neutral.score1095
