import U68BoundJet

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
variable {D : Type} [Finite D] [Nonempty D] {t : ℝ}
local notation "p" => v.resPrime.val

/-- The actual range of each tap can be smaller than its assigned alphabet.
Monotonicity of log bounds the cost by the assigned alphabet size. -/
theorem tap_ub {X : Type} [Finite X] (ht : 0 ≤ t) (f : Z.ι → D → X) :
    (Read.tap (up t) f : Read Z.series (fun _ => Env.atom I D)).UB ⊥
      (Asymptotic.const Z.U (I.mass * t * Real.log (Nat.card X))) := by
  have hf : ∀ᶠ i in Z.U, (Env.atom I D).Typed I (f i) :=
    Eventually.of_forall fun _ => Env.typed_atom
  have h := Read.tap_ub (L := Z.series) (up t) 0 hf
  simp only [Read.tap_zero,temp_up,temp_zero,sub_zero,max_eq_left ht,Sector.width_const] at h
  apply h.weaken
  rw [← Asymptotic.mk_const]
  apply Asymptotic.mk_mono
  filter_upwards with i
  have hp : 0 < (Set.range (f i)).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty _)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hp)
    (by exact_mod_cast (Set.range (f i)).ncard_le_card)) (mul_nonneg I.mass_pos.le ht)

end
end Erdos366.Product
