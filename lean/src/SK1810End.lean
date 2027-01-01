import SK1804End
import SK1809End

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


open Erdos366.UniformStep (grain log_large)
open Real
set_option maxHeartbeats 620000

theorem ratio1810 :
    Tendsto (fun G : ℕ => ((log G)^8 + 1) / (log G)^8) atTop (𝓝 1) ∧
    ∀ G : ℕ, 2 ≤ G →
      (log G)^8 + 1 ∉ Set.Icc ((log G)^8) ((log G)^8 + grain G) := by
  constructor
  · have t : Tendsto (fun G : ℕ => (log G)^8) atTop atTop := by
      refine tendsto_atTop.2 (fun b => ?_)
      filter_upwards [log_large b,log_large 1] with G hb h₁
      exact hb.trans (le_self_pow₀ h₁ (by decide : (8:ℕ) ≠ 0))
    have p := (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_inv_atTop_zero.comp t)
    rw [add_zero] at p
    refine p.congr' ?_
    filter_upwards [log_large 1] with G h
    have hn : log G ≠ 0 := by linarith
    change 1 + ((log G)^8)⁻¹ = _
    rw [add_div, div_self (pow_ne_zero _ hn), one_div]
  · intro G hG h
    have hl : 0 < log G := log_pos (by exact_mod_cast (show 1 < G from hG))
    have hh : grain G < 1 := by
      rw [grain, exp_lt_one_iff]
      exact neg_neg_of_pos (by positivity)
    exact hh.not_ge (le_of_add_le_add_left h.2)

theorem basis1810 (fields : classInput1809) (estimate : mass1808) : framed7211496 := by
  exact framed1804 (intervals1808 (tower1809 fields) estimate)

theorem source1810 (fields : classInput1809) (estimate : mass1808) : remaining1492 := by
  exact calibrationPlan1496 (basis1810 fields estimate)

theorem selected1810 (fields : classInput1809) (estimate : mass1808) : selected74 := by
  exact select1492 (source1810 fields estimate)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ratio1810
#print axioms Erdos366.Skeleton.Neutral.basis1810
#print axioms Erdos366.Skeleton.Neutral.source1810
#print axioms Erdos366.Skeleton.Neutral.selected1810
