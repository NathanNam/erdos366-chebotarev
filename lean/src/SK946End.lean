import SK944End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {κ : ℝ} {L : ScaledModel v κ}
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j))
set_option maxHeartbeats 6000000
set_option maxRecDepth 31000

theorem cascade946 {N : ℕ} (base : Read L.series A)
    (low high : Fin (N+1) → Read L.series A) (cost : Fin (N+1) → Asymptotic L.U)
    (paid : ∀ j, (high j).UB (low j) (cost j))
    (step : ∀ j : Fin N, low j.castSucc ≤ base ⊔ high j.succ)
    (last : low (Fin.last N) ≤ base) :
    (base ⊔ high 0).UB base (∑ j, cost j) := by
  induction N with
  | zero =>
    rw [Fin.sum_univ_one]
    exact ((paid 0).sup_left base).mono le_rfl (sup_le le_rfl last)
  | succ N ih =>
    have tail := ih (fun j => low j.succ) (fun j => high j.succ) (fun j => cost j.succ)
      (fun j => paid j.succ) (fun j => step j.succ) last
    rw [Fin.sum_univ_succ]
    refine Read.UB.trans ((paid 0).sup_left base) (tail.mono ?_ le_rfl)
    exact sup_le le_sup_left (step 0)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cascade946
