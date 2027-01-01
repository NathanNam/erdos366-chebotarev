import SK1322End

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


open Finset Sensor ScaledModel
set_option maxHeartbeats 1280000
set_option maxRecDepth 65000
variable {N : ℕ} {B : Type} [Field B]

theorem telescope1323 (x : Fin (N+1) → B) :
    (∑ k : Fin N, (x k.castSucc - x k.succ)) + x (Fin.last N) = x 0 := by
  have h := (Fin.sum_univ_castSucc x).symm.trans (Fin.sum_univ_succ x)
  rw [sum_sub_distrib]
  rw [sub_add_eq_add_sub]
  exact sub_eq_iff_eq_add.mpr h

theorem combine1323 (V y r : Fin (N+1) → B)
    (h : ∀ k : Fin N, r k.castSucc = y k.castSucc + V k.succ * r k.succ)
    (ht : r (Fin.last N) = y (Fin.last N)) :
    (∑ k, (∏ i ∈ Iic k, V i) * y k) = V 0 * r 0 := by
  let p := fun k => ∏ i ∈ Iic k, V i
  have hp (k : Fin N) : p k.succ = V k.succ * p k.castSucc := by
    have hi : Iic k.succ = insert k.succ (Iic k.castSucc) := by
      ext i
      simp only [mem_insert,mem_Iic,Fin.le_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
      omega
    have hn : k.succ ∉ Iic k.castSucc := by
      simp only [mem_Iic,Fin.le_def,Fin.val_succ,Fin.val_castSucc]
      omega
    unfold p
    rw [hi,prod_insert hn]
  have hz : p 0 = V 0 := by
    have hi : Iic (0 : Fin (N+1)) = {0} := by
      ext i
      simp only [mem_singleton,mem_Iic,Fin.le_def,Fin.ext_iff,Fin.val_zero]
      omega
    unfold p
    rw [hi,prod_singleton]
  have he (k : Fin N) : p k.castSucc * y k.castSucc =
      p k.castSucc * r k.castSucc - p k.succ * r k.succ := by
    rw [h,hp]
    ring
  have e := telescope1323 (fun k => p k * r k)
  rw [hz] at e
  rw [Fin.sum_univ_castSucc]
  refine Eq.trans ?_ e
  exact congrArg₂ (· + ·) (sum_congr rfl fun k _ => he k) (by rw [ht])

variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype D] [DecidableEq D]
    {κ : ℝ} {L : ScaledModel v κ} {X : L.ι → Type}
    (x : Fin N → D → ∀ j, X j → L.B) (n₀ : D → ∀ j, X j → L.B)
    (w : Fin (N+1) → D → L.I → L.B)

theorem diagonal1323 (j : L.ι) (z : X j) (i : D)
    (y : Fin (N+1) → L.B) (hy : ∀ k : Fin N, y k.castSucc = x k i j z)
    (ht : y (Fin.last N) = n₀ i j z) :
    let M := fun k : Fin N => fun m : L.I => Matrix.diagonal (fun d => w k.succ d m)
    (∑ k, (∏ a ∈ Iic k, w a i j.1) * y k) = w 0 i j.1 * raw983 (L:=L) x n₀ M 0 i j z := by
  intro M
  refine combine1323 (fun k => w k i j.1) y (fun k => raw983 (L:=L) x n₀ M k i j z) ?_ ?_
  · intro k
    simp only [raw983,Fin.reverseInduction_castSucc,hy]
    simp [M,Matrix.diagonal_apply]
  · rw [raw983,Fin.reverseInduction_last,ht]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.telescope1323
#print axioms Erdos366.Skeleton.Neutral.combine1323
#print axioms Erdos366.Skeleton.Neutral.diagonal1323
