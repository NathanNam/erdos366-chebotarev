import SK282End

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

variable {S : Type} {N : ℕ}

/-- Prefix of the chain in one sector, including the first and last slots. -/
def edgePath287 (s : S) (j : Fin (N+1)) : Finset (S × Fin (N+1)) :=
  (Finset.Iic j).map ⟨Prod.mk s, fun _ _ h => congrArg Prod.snd h⟩

/-- The first slot starts at zero. All later slots are differences of
successive values on the same chain. -/
def increment287 (a : S → Fin (N+1) → ℝ) (p : S × Fin (N+1)) : ℝ :=
  a p.1 p.2 - Fin.cases (motive := fun _ => ℝ) 0 (fun j => a p.1 j.castSucc) p.2

theorem rangeStep287 (j : Fin N) :
    Finset.Iic j.succ = insert j.succ (Finset.Iic j.castSucc) := by
  ext i
  rw [mem_Iic,mem_insert,mem_Iic,Fin.ext_iff]
  change i.val ≤ j.val + 1 ↔ i.val = j.val + 1 ∨ i.val ≤ j.val
  omega

theorem product287 {M : Type} [CommMonoid M] (V : S × Fin (N+1) → M) (s : S) (j : Fin N) :
    (∏ p ∈ edgePath287 s j.succ, V p) =
      (∏ p ∈ edgePath287 s j.castSucc, V p) * V (s,j.succ) := by
  have hn : j.succ ∉ Finset.Iic j.castSucc := by
    rw [mem_Iic]
    exact Nat.not_succ_le_self j.val
  rw [edgePath287,edgePath287,Finset.prod_map,Finset.prod_map,rangeStep287,
    Finset.prod_insert hn,mul_comm]
  rfl

theorem telescope287 (a : S → Fin (N+1) → ℝ) (s : S) (j : Fin (N+1)) :
    (∑ p ∈ edgePath287 s j, increment287 a p) = a s j := by
  rw [edgePath287,Finset.sum_map]
  change (∑ i ∈ Finset.Iic j, increment287 a (s,i)) = _
  induction j using Fin.induction with
  | zero =>
    have hz : Finset.Iic (0 : Fin (N+1)) = {0} := by
      ext i
      rw [mem_Iic,mem_singleton,Fin.ext_iff]
      change i.val ≤ 0 ↔ i.val = 0
      omega
    rw [hz,Finset.sum_singleton]
    exact sub_zero _
  | succ j ih =>
    have hn : j.succ ∉ Finset.Iic j.castSucc := by
      rw [mem_Iic]
      exact Nat.not_succ_le_self j.val
    rw [rangeStep287,Finset.sum_insert hn,ih]
    change (a s j.succ - a s j.castSucc) + a s j.castSucc = _
    exact sub_add_cancel _ _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.edgePath287
#print axioms Erdos366.Skeleton.Neutral.increment287
#print axioms Erdos366.Skeleton.Neutral.rangeStep287
#print axioms Erdos366.Skeleton.Neutral.product287
#print axioms Erdos366.Skeleton.Neutral.telescope287
