import SK1176End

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


open Real
set_option maxHeartbeats 1200000

/-- Spectral 4859, 5059 and 5093–5112, per unit κ. The three terms
    are the shift, the norm bound, and the leading penalty debit. -/
theorem totalM1177 {l u Y : ℝ} (ω C₀ : ℝ) (hl : 0 < l) (hu : l < u) (hY : 0 < Y) :
    let t := Y / sqrt (u/l - 1)
    let L := sqrt (Y^2 + t^2)
    let m := ω/l
    (m * (log L - 1/2 - C₀) - (ω/u) * log t) + m/2 +
      m * (C₀ + (1 - eulerMascheroniConstant)/2) =
      ω * (1/l - 1/u) * (log Y + modePsi (u/l)) := by
  intro t L m
  have hu₀ : 0 < u := hl.trans hu
  have hs : 0 < u/l := div_pos hu₀ hl
  have hd : 0 < u/l - 1 := sub_pos.mpr ((one_lt_div hl).mpr hu)
  have ht : log t = log Y - log (u/l - 1)/2 := by
    rw [show t = Y / sqrt (u/l - 1) from rfl,
      log_div hY.ne' (sqrt_pos.mpr hd).ne',log_sqrt hd.le]
  have hsq : Y^2 + t^2 = Y^2 * (u/l / (u/l - 1)) := by
    rw [show t = Y / sqrt (u/l - 1) from rfl,div_pow,sq_sqrt hd.le]
    rw [← mul_div_assoc,eq_div_iff hd.ne',add_mul,div_mul_cancel₀ _ hd.ne']
    ring
  have hL : log L = log Y + log (u/l / (u/l - 1))/2 := by
    rw [show L = sqrt (Y^2 + t^2) from rfl,log_sqrt (by positivity),hsq,
      log_mul (by positivity) (div_pos hs hd).ne',log_pow]
    push_cast
    ring
  have hm : m = (ω/u) * (u/l) := by
    unfold m
    field_simp
  have hw : ω * (1/l - 1/u) = (ω/u) * (u/l - 1) := by
    field_simp
  have hψ : (u/l - 1) * modePsi (u/l) =
      ((u/l) * (1 - eulerMascheroniConstant + log (u/l / (u/l - 1))) + log (u/l - 1))/2 := by
    unfold modePsi
    rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by norm_num)]
    ring
  rw [ht,hL,hm,hw,mul_assoc (ω/u) (u/l - 1),mul_add (u/l - 1),hψ]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.totalM1177
