import U68BoundTap

namespace Erdos366.Product
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter MeasureTheory NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open Erdos366.Columns Erdos366.Action Erdos366.Cyclic Erdos366.Rho
open Erdos366.Sep Erdos366.Tile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (I : Sector)
variable {D : Type} [Finite D] [Nonempty D]
local notation "p" => v.resPrime.val

variable {δ : Type} [Fintype δ] (Y : δ → Type)
variable (R : δ → Read Z.series (fun _ => Env.atom I D)) (t : ℝ)

/-- The sum bound survives joins of readings on the same argument.
It also covers an empty family. -/
theorem sum_ub (h : ∀ r, (R r).UB ⊥
      (Asymptotic.const Z.U (I.mass * t * Real.log (Nat.card (Y r))))) :
    (Finset.univ.sup R).UB ⊥ (Asymptotic.const Z.U (I.mass * t * ∑ r, Real.log (Nat.card (Y r)))) := by
  have h' := Read.ub_finset_sup (R := R) (d := Finset.univ) (S := fun _ => ⊥)
    (e := fun r => Asymptotic.const Z.U (I.mass * t * Real.log (Nat.card (Y r))))
    (fun r _ => h r)
  rwa [Finset.sup_bot,← map_sum,← Finset.mul_sum] at h'

theorem sum_cost (h : ∀ r, (R r).UB ⊥
      (Asymptotic.const Z.U (I.mass * t * Real.log (Nat.card (Y r))))) :
    (Finset.univ.sup R).cost ≤ (Asymptotic.const Z.U (I.mass * t * ∑ r, Real.log (Nat.card (Y r)))) := by
  simpa only [Read.cost_bot,zero_add] using (sum_ub Z I Y R t h).cost

variable [∀ r, Finite (Y r)] [∀ r, Nonempty (Y r)]

theorem log_card_product :
    Real.log (Nat.card ((r : δ) → Y r)) = ∑ r, Real.log (Nat.card (Y r)) := by
  rw [Nat.card_pi,Nat.cast_prod,Real.log_prod]
  exact fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne'

theorem product_ub (h : ∀ r, (R r).UB ⊥
      (Asymptotic.const Z.U (I.mass * t * Real.log (Nat.card (Y r))))) :
    (Finset.univ.sup R).UB ⊥ (Asymptotic.const Z.U (I.mass * t * Real.log (Nat.card ((r : δ) → Y r)))) := by
  rw [log_card_product Y]
  exact sum_ub Z I Y R t h

theorem product_cost (h : ∀ r, (R r).UB ⊥
      (Asymptotic.const Z.U (I.mass * t * Real.log (Nat.card (Y r))))) :
    (Finset.univ.sup R).cost ≤ (Asymptotic.const Z.U (I.mass * t * Real.log (Nat.card ((r : δ) → Y r)))) := by
  simpa only [Read.cost_bot,zero_add] using (product_ub Z I Y R t h).cost

end
end Erdos366.Product
