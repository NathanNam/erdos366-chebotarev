import SK639End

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


open Matrix Erdos366.Change Erdos366.Hermite
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "H" => Matrix ι ι ℂ

set_option maxHeartbeats 4300000
set_option maxRecDepth 15000

open Finset
open scoped BigOperators
variable {N : ℕ} {ω : ℂ}

variable {X C : Matrix ι ι ℂ}

theorem telescope640 (hw : IsPrimitiveRoot ω N) (hx : ‖X‖ < 1) (hc : ‖C‖ < 1)
    (W h : ι → ℂ) (k : ℕ) (hk : 0 < k) (hn : 2*k+2 < N) :
    (∑ t : Fin N, tail638 X C W h 0 (ω^t.val)) =
      (N:ℂ) * (h ⬝ᵥ C *ᵥ h) + ∑ t : Fin N, tail638 X C W h k (ω^t.val) := by
  have step (j : ℕ) (hj : 2*j+4 < N) :
      (∑ t : Fin N, tail638 X C W h j (ω^t.val)) =
      (if j = 0 then (N:ℂ)*(h ⬝ᵥ C *ᵥ h) else 0) +
        ∑ t : Fin N, tail638 X C W h (j+1) (ω^t.val) := by
    rw [← modes639 hw X C W h j hj,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => step638 hx hc ?_ W h j
    rw [norm_pow,hw.norm'_eq_one (by omega),one_pow]
  induction k with
  | zero => omega
  | succ j ih =>
    by_cases h₀ : j = 0
    · subst j
      exact step 0 (by omega)
    rw [ih (by omega) (by omega),step j (by omega),ite_eq_right h₀,zero_add]

theorem residual640 (hw : IsPrimitiveRoot ω N) (hx : ‖X‖ < 1) (hc : ‖C‖ < 1)
    (W h : ι → ℂ) (k : ℕ) (hk : 0 < k) (hn : 2*k+2 < N) :
    (∑ t : Fin N, increment C ((ω^t.val)^2 • X) ((ω^t.val) • W) h) =
      (N:ℂ)*increment C 0 0 h - ∑ t : Fin N, tail638 X C W h k (ω^t.val) := by
  simp only [initial638,Finset.sum_sub_distrib]
  rw [linear639 hw (by omega),telescope640 hw hx hc W h k hk hn,increment_zero]
  ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.telescope640
#print axioms Erdos366.Skeleton.Neutral.residual640
