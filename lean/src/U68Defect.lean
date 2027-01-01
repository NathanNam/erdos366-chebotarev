import U68DefectProbe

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

/-- At a smaller requested temperature the same fixed argument has
the usual alphabet bound and can be restored at the difference of
the two allowances. No group structure or surjectivity is needed. -/
theorem tap_bounds {X : Type} [Finite X] {s : ℝ}
    (f : Z.ι → D → X) (hs : 0 ≤ s) (hst : s ≤ t) :
    (Read.tap (up s) f : Read Z.series (fun _ => Env.atom I D)).UB ⊥
      (Asymptotic.const Z.U (I.mass * s * Real.log (Nat.card X))) ∧
    (Read.tap (up t) f : Read Z.series (fun _ => Env.atom I D)).UB (Read.tap (up s) f)
      (Asymptotic.const Z.U (I.mass * t * Real.log (Nat.card X)) -
        Asymptotic.const Z.U (I.mass * s * Real.log (Nat.card X))) := by
  refine ⟨tap_ub Z I hs f,?_⟩
  have hf : ∀ᶠ i in Z.U, (Env.atom I D).Typed I (f i) :=
    Eventually.of_forall fun _ => Env.typed_atom
  have h := Read.tap_ub (L := Z.series) (up t) (up s) hf
  have hd := sub_nonneg.mpr hst
  simp only [temp_up,max_eq_left hd,Sector.width_const] at h
  apply h.weaken
  rw [← map_sub,← sub_mul,← mul_sub,← Asymptotic.mk_const]
  apply Asymptotic.mk_mono
  filter_upwards with i
  have hp : 0 < (Set.range (f i)).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty _)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hp)
    (by exact_mod_cast (Set.range (f i)).ncard_le_card)) (mul_nonneg I.mass_pos.le hd)

end
end Erdos366.Product
