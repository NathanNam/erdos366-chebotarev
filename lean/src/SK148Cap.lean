import SK147End
import H68Floor
import R68Joins

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8000

open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {v : FinPlace K} {κ : ℝ} (Z : ScaledModel v κ) (I : Sector)
open OAI.NumberTheory.Beal.Profile Erdos366.Rho Erdos366.Sep Erdos366.Raise

theorem singleBand {u w Y h : ℝ} (hu : 0 < u) (hh : 0 ≤ h) (he : w*h ≤ Y) :
    Admissible (Set.Icc u w) Y (rise 0 h (Set.Icc u w)) := by
  refine ⟨(isBand_Icc hu w).window_rise _ _,Eventually.of_forall fun _ hz =>
    rise_of_notMem _ _ hz,Eventually.of_forall fun z hz => ?_⟩
  rw [rise_of_mem _ _ hz, max_eq_right hh]
  exact (mul_le_mul_of_nonneg_right hz.2 hh).trans he

/-- Restrict to T_P and add the floor, on the original p-power quotient.
The supplied and the requested jets use exactly the same precision. -/
theorem capRise (hκ : 0 < κ) {u w H T D : ℝ} (hu : 0 < u) (hD : 0 ≤ D) (hT : 0 ≤ T) (hH : T ≤ H)
    (g : Gal(K/ℚ)) {j N r s : ℕ} (hr : 0 < r) (hn : 1 ≤ N)
    (hj : j+N-1 ≤ r) (hs : r < s) (he : w*H ≤ top v.resPrime N r s) :
    let J := fun F f => arithmetic Z I (Erdos366.SplitDigits.incl v) g F j r s f
    J D (rise 0 (T-D) (Set.Icc u w)) ≤
      J 0 (rise 0 H (Set.Icc u w)) ⊔ Probe.tap (up D) := by
  intro J
  have ha := singleBand hu (hT.trans hH) he
  have ht : w*T ≤ top v.resPrime N r s := by
    rcases le_or_gt 0 w with hw|hw
    · exact (mul_le_mul_of_nonneg_left hH hw).trans he
    · have hp : 0 < Real.log (v.resPrime.val : ℝ) :=
        Real.log_pos (by exact_mod_cast v.resPrime.property.one_lt)
      exact (mul_nonpos_of_nonpos_of_nonneg hw.le hT).trans (by unfold top; positivity)
  have hb := singleBand hu hT ht
  have hc : J 0 (rise 0 T (Set.Icc u w)) ≤ J 0 (rise 0 H (Set.Icc u w)) := by
    have hle : rise 0 T (Set.Icc u w) ≤ rise 0 H (Set.Icc u w) := by
      intro z
      by_cases hz : z ∈ Set.Icc u w
      · rw [rise_of_mem _ _ hz,rise_of_mem _ _ hz]
        exact max_le_max le_rfl hH
      · rw [rise_of_notMem _ _ hz,rise_of_notMem _ _ hz]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    apply sup_eq_right.mp
    exact (literal_sup Z I (Erdos366.Action.branchOf (v := v)
      (Erdos366.SplitDigits.incl v) g) (up 0) hκ hs hn hj (isBand_Icc hu w)
        hb.1 ha.1 hb.2.1 ha.2.1 hb.2.2 ha.2.2).symm.trans
      (congrArg (J 0) (sup_eq_right.mpr hle))
  have hlow : lowered (D-0) (rise 0 T (Set.Icc u w)) = rise 0 (T-D) (Set.Icc u w) := by
    funext z
    unfold lowered
    by_cases hz : z ∈ Set.Icc u w
    · rw [rise_of_mem _ _ hz,rise_of_mem _ _ hz,max_eq_right hT,sub_zero]
    · rw [rise_of_notMem _ _ hz,rise_of_notMem _ _ hz,sub_zero,max_eq_left (sub_nonpos.mpr hD)]
  have hrise := raise_floor Z I (Erdos366.SplitDigits.incl v) g hD hκ hs hn hr
    hj (isBand_Icc hu w) hb
  rw [hlow] at hrise
  exact hrise.ge.trans (sup_le_sup hc le_rfl)

end
end Erdos366.Skeleton.Neutral
