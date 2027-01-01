import SK753End
import SK758End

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


open Erdos366.Noise Finset Erdos366.A6 Sensor WindowPrice Real
set_option maxHeartbeats 2500000

theorem telescoping759 {N : ℕ} (f : ℕ → ℝ) :
    ∑ j : Fin N, (f j.val - f (j.val+1)) = f 0 - f N := by
  have h : f 0 + ∑ j : Fin N, f (j.val+1) = (∑ j : Fin N, f j.val) + f N :=
    (Fin.sum_univ_succ (fun k : Fin (N+1) => f k.val)).symm.trans (Fin.sum_univ_castSucc _)
  rw [sum_sub_distrib]
  linarith only [h]

variable {K D X J : Type} [LinearOrder D] [Fintype D] [Field K] {N : ℕ} {A : Env X}
    [Fintype X] (P : Mux K A J D N) (s : Fin N → Bands D) (a : Fin N → ℝ)
    (f : Fin N → X → ℂ) (c : Fin N → ℂ)
local notation "w[" i "," j "]" => (Mux.weight P i * ratio (Mux.base P i)^j)

theorem telescope759 :
    charge753 P s a f c =
      ((∑ i, endMass753 P i) * (1 - eulerMascheroniConstant)/2) +
      ∑ j : Fin N, ((∑ i, (head758 w[i,j.val] - head758 w[i,(j.val+1)])) +
        (((s j).r * rmean (fun x => ‖f j x - c j‖^2) + (s j).cap)/2 - a j * (s j).P0)) := by
  rw [charge753,sum_add_distrib,← add_assoc]
  refine congrArg (· + _) ?_
  rw [sum_comm,sum_mul,sum_div,
      ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [telescoping759 (fun m => head758 w[i,m]),pow_zero,mul_one]
  unfold endMass753 head758
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.telescoping759
#print axioms Erdos366.Skeleton.Neutral.telescope759
