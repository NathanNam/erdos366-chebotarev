import SK290End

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
variable {N : ℕ} {A : Type} [CommRing A]

def prod333 (e : Fin (N+1) → A) (j : Fin (N+1)) : A :=
  ∏ i ∈ Finset.Iic j, e i

theorem first333 (e : Fin (N+1) → A) : prod333 e 0 = e 0 := by
  have hz : Finset.Iic (0 : Fin (N+1)) = {0} := by
    ext i
    rw [mem_Iic,mem_singleton,Fin.ext_iff]
    change i.val ≤ 0 ↔ i.val = 0
    omega
  rw [prod333,hz,prod_singleton]

theorem next333 (e : Fin (N+1) → A) (i : Fin N) :
    prod333 e i.succ = e i.succ * prod333 e i.castSucc := by
  have hn : i.succ ∉ Finset.Iic i.castSucc := by
    rw [mem_Iic]
    exact Nat.not_succ_le_self i.val
  rw [prod333,rangeStep287,prod_insert hn]
  rfl

/-- The transmission errors telescope with exactly the prefix products. -/
theorem telescope333 (e a y : Fin (N+1) → A) (w : A) (d : Fin N → A)
    (ht : y (Fin.last N) = a (Fin.last N))
    (hs : ∀ i : Fin N, y i.castSucc = a i.castSucc + e i.succ * y i.succ + w*d i) :
    e 0*y 0 - (∑ j, prod333 e j * a j) = w * ∑ i : Fin N, prod333 e i.castSucc * d i := by
  have he : (∑ i : Fin N, prod333 e i.castSucc * y i.castSucc) =
      ∑ i : Fin N, (prod333 e i.castSucc * a i.castSucc + prod333 e i.succ * y i.succ +
        w * (prod333 e i.castSucc * d i)) := by
    refine sum_congr rfl fun i _ => ?_
    rw [hs i,next333]
    ring
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at he
  have hi := (Fin.sum_univ_succ (fun j : Fin (N+1) => prod333 e j * y j)).symm.trans
    (Fin.sum_univ_castSucc (fun j : Fin (N+1) => prod333 e j * y j))
  rw [first333,ht,he] at hi
  rw [Fin.sum_univ_castSucc (fun j => prod333 e j * a j)]
  linear_combination hi

theorem anchored333 (e a y : Fin (N+1) → A) (w : A)
    (ht : y (Fin.last N) = a (Fin.last N))
    (hs : ∀ i : Fin N, w ∣ y i.castSucc - (a i.castSucc + e i.succ * y i.succ)) :
    w ∣ e 0*y 0 - ∑ j, prod333 e j * a j := by
  choose d hd using hs
  exact ⟨_,telescope333 e a y w d ht fun i => by rw [sub_eq_iff_eq_add.mp (hd i),add_comm]⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prod333
#print axioms Erdos366.Skeleton.Neutral.first333
#print axioms Erdos366.Skeleton.Neutral.next333
#print axioms Erdos366.Skeleton.Neutral.telescope333
#print axioms Erdos366.Skeleton.Neutral.anchored333
