import CN11Price
namespace Erdos366.RestoreGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.SplitDigits Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val

variable {x y : Ω.Val (fun _ => 𝓞 E)} {b : 𝓞 E} {B : Set ℝ} {t H d : ℝ}

/-- Directed subtraction at the old marker. The difference is the
readable conjugated digit. Neither old letter nor new is assumed
tapped at the marker height. -/
theorem undo (hb : b ≠ 0) (band : IsBand B) (top : H ≤ t)
    (loss : ∀ r ∈ B, κ * -Real.log (v.abv b) / r ≤ d)
    (tx : Ω.Typed I x) (fx : Ω.At 0 x)
    (hy : Z.RealizesProfile Ω (.full I) (rise 0 H B) y)
    (digit : Ω.At (up t) (y - b • x)) :
    Z.RealizesProfile Ω (.full I) (rise 0 (max 0 (H-d)) B) x := by
  have h := (band.window_rise 0 H).toRadial
  have ht : Ω.Typed I (b • x) := tx.map (fun _ z => b*z)
  have hf : Ω.At 0 (b • x) := fx.map (fun _ z => b*z)
  have e : Z.RealizesProfile Ω (.full I) (rise 0 H B) (y - b • x) := by
    refine ScaledModel.RealizesProfile.of_at (hy.typed.sub ht) (hy.floor.sub hf) digit h ?_
    intro r _
    by_cases hr : r ∈ B
    · rw [rise_of_mem _ _ hr]; exact max_le_max le_rfl top
    · rw [rise_of_notMem _ _ hr]; exact le_max_left _ _
  have z := hy.sub e
  rw [sub_sub_cancel,ScaledModel.RealizesProfile.smul_iff h hb] at z
  refine z.mono (h.tilt (Z.val_glob hb).nonneg)
    (band.window_rise 0 (max 0 (H-d))).toRadial ?_
  intro r _
  by_cases hr : r ∈ B
  · rw [rise_of_mem _ _ hr,rise_of_mem _ _ hr]
    exact max_le (le_max_left ..) (max_le_max le_rfl
      (sub_le_sub (le_max_right ..) (loss r hr)))
  · rw [rise_of_notMem _ _ hr]; exact le_max_left ..

end
end Erdos366.RestoreGate
