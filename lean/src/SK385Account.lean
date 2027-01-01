import SK385Mass
import SK384Edge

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


open PowerPrice Finset
variable {N : ℕ} {I : Type}

theorem account385 (W m : Fin (N+1) → ℝ) (C : I → ℝ) (R : I → Fin (N+1) → ℝ)
    (T : Fin N → ℝ) (i : I)
    (hl : m (Fin.last N) = W (Fin.last N))
    (hm : ∀ j : Fin N, m j.castSucc = W j.castSucc - W j.succ)
    (hR : ∀ j, 0 < R i j) (hT : ∀ j, 0 < T j) :
    ∑ j, m j * before385 (targets384 C R T i) j =
      W 0*C i - (∑ j, m j * Real.log (R i j)) + ∑ j : Fin N, W j.succ*Real.log (T j) := by
  rw [byEdge385 m W _ hl hm, Fin.sum_univ_succ,
      Fin.sum_univ_castSucc (fun j => m j * Real.log (R i j))]
  have h := (Fin.sum_univ_succ (fun j => W j * Real.log (R i j))).symm.trans
    (Fin.sum_univ_castSucc (fun j => W j * Real.log (R i j)))
  simp only [targets384,Fin.cases_zero,Fin.cases_succ,hm,hl,
    Real.log_mul (hR _).ne' (hT _).ne',mul_sub,mul_add,sub_mul,sum_add_distrib,sum_sub_distrib]
  linarith

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.account385
