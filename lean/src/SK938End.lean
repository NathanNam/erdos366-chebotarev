import SK935End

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


open Real Profile MeasureTheory
variable {r₀ l u h b d R : ℝ}
set_option maxHeartbeats 4800000
set_option maxRecDepth 25000

def extra938 (l u h b d R : ℝ) :=
  rise 0 h (Set.Ico l u ∩ {r | r * (h-b) ≤ d-R})

theorem radial938 (hl : 0 < l) :
    Radial 0 (extra938 l u h b d R) := by
  apply radial_rise 0 h (measurableSet_Ico.inter
    (measurableSet_le (measurable_id'.mul measurable_const) measurable_const))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hl)] with r hr
  exact fun e => hr.not_ge e.1.1

theorem upper938 (r : ℝ) :
    extra938 l u h b d R r ≤ rise 0 h (Set.Ico l u) r := by
  unfold extra938 rise
  split
  · rename_i he
    rw [ite_eq_left he.1]
  split
  · exact le_max_left ..
  exact le_rfl

theorem input938 {w f r : ℝ} (hr : 0 < r) (hw : 0 < w) (hd : d-R ≤ w)
    (hf : 0 ≤ f) (hb : l ≤ r → b ≤ f) :
    extra938 l u h b d R r - w/r ≤ f := by
  have he : 0 ≤ w/r := div_nonneg hw.le hr.le
  unfold extra938 rise
  split
  · rename_i h'
    rw [sub_le_iff_le_add]
    refine max_le (add_nonneg hf he) ?_
    have ha := hb h'.1.1
    have hi : h-b ≤ w/r := (le_div_iff₀' hr).mpr ((show r*(h-b) ≤ d-R from h'.2).trans hd)
    linarith only [ha,hi]
  exact (sub_nonpos.mpr he).trans hf

theorem interior938 (l u r C δ R : ℝ) (hl : l ≤ r) (hu : r < u) :
    ∀ᶠ S : ℝ in atTop, ∀ h b : ℝ, h-b ≤ S+C → 0 ≤ h → 0 ≤ r →
      extra938 l u h b (S*u+δ) R r = h := by
  filter_upwards [eventually_ge_atTop ((r*C+R-δ)/(u-r))] with S hS h b he hh hr
  have h₁ := (div_le_iff₀ (sub_pos.mpr hu)).mp hS
  have h₂ : r * (h-b) ≤ S*u+δ-R := by linarith only [h₁,mul_le_mul_of_nonneg_left he hr]
  unfold extra938 rise
  exact (ite_eq_left (show r ∈ Set.Ico l u ∩ {x | x*(h-b) ≤ S*u+δ-R} from
    ⟨⟨hl,hu⟩,h₂⟩)).trans (max_eq_right hh)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extra938
#print axioms Erdos366.Skeleton.Neutral.radial938
#print axioms Erdos366.Skeleton.Neutral.upper938
#print axioms Erdos366.Skeleton.Neutral.input938
#print axioms Erdos366.Skeleton.Neutral.interior938
