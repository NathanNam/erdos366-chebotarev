import SK743End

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


open Matrix Finset Erdos366.Chain Erdos366.Noise Sensor WindowPrice
set_option maxHeartbeats 2400000
set_option maxRecDepth 17000

theorem path745 {n : ℕ} (w L r : Fin (n+1) → ℝ) (U : Fin n → ℝ) (C : ℝ)
    (h₀ : r 0 = C + L 0) (h : ∀ j : Fin n, r j.succ = U j + L j.succ) :
    ∑ k, w k * r k = w 0 * C + w (Fin.last n) * L (Fin.last n) +
      ∑ j : Fin n, (w j.castSucc * L j.castSucc + w j.succ * U j) := by
  have he : w 0 * L 0 + ∑ j : Fin n, w j.succ * L j.succ =
      (∑ j : Fin n, w j.castSucc * L j.castSucc) + w (Fin.last n) * L (Fin.last n) :=
    (Fin.sum_univ_succ (fun k => w k * L k)).symm.trans (Fin.sum_univ_castSucc _)
  rw [Fin.sum_univ_succ,h₀]
  simp only [h,mul_add,sum_add_distrib]
  linarith only [he]

variable {I D : Type} [Fintype D] [DecidableEq D] {bs : List (Link I D)}
    {K X J : Type} [Field K] {A : Env X} {ρ : I → ℝ} {e : D → I}
    (P : Mux K A J D bs.length) (C : D → ℝ) (T : Matrix D D ℂ)

def mass745 (i : D) (n : ℕ) := P.weight i * (ratio (P.base i))^n

theorem total745
    (hx : ∀ i, ρ (e i) = C i + Real.log (inlet T bs i i).re)
    (hy : ∀ (j : Fin bs.length) i, ρ ((bs.get j).e i) =
      Real.log ((bs.get j).U i i).re + Real.log (inlet T (bs.drop (j.val+1)) i i).re) :
    debit691 P (track691 bs e ρ) =
      (∑ i, P.weight i * C i) +
      (∑ i, mass745 P i bs.length * Real.log (T i i).re) +
      ∑ j : Fin bs.length, ∑ i,
        (mass745 P i j.val * Real.log ((bs.get j).L i i).re +
          mass745 P i (j.val+1) * Real.log ((bs.get j).U i i).re) := by
  rw [debit691,← sum_add_distrib,show
    (∑ j : Fin bs.length, ∑ i,
      (mass745 P i j.val * Real.log ((bs.get j).L i i).re +
        mass745 P i (j.val+1) * Real.log ((bs.get j).U i i).re)) = _ from sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  let L := fun j : Fin (bs.length+1) => Real.log (inlet T (bs.drop j.val) i i).re
  let U := fun j : Fin bs.length => Real.log ((bs.get j).U i i).re
  let w := fun j : Fin (bs.length+1) => mass745 P i j.val
  have h₀ : track691 bs e ρ i 0 = C i + L 0 := by
    simpa only [track691,Fin.cases_zero,L,Fin.val_zero,List.drop_zero] using hx i
  have hL (j : Fin bs.length) : L j.castSucc = Real.log ((bs.get j).L i i).re := by
    dsimp only [L,Fin.val_castSucc]
    rw [← List.cons_get_drop_succ (n:=j),inlet]
  have hf : L (Fin.last bs.length) = Real.log (T i i).re := by
    rw [show L (Fin.last bs.length) = Real.log (inlet T (bs.drop bs.length) i i).re from rfl,
      List.drop_length,inlet]
  have h := path745 w L (track691 bs e ρ i) U (C i) h₀ (fun j => hy j i)
  have hw : w 0 = P.weight i := by simp [w,mass745]
  simp only [hL,hf,hw] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.path745
#print axioms Erdos366.Skeleton.Neutral.mass745
#print axioms Erdos366.Skeleton.Neutral.total745
