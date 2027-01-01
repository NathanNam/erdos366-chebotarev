import SK1195End
import SK959End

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


open Real Finset
set_option maxHeartbeats 8500000
set_option maxRecDepth 45000

def lidCost1196 (H S h l u α β c r : ℝ) : ℝ :=
  max 0 (H + S - (H*l + α + (S*u + β))/r) +
    max 0 (min (H - (H*l+α)/r) (-S + (S*u+β)/r) - h - c/r)

def hinge1196 (D h l d r : ℝ) := D + h - (D*l+d)/r

theorem split1196 {x y : ℝ} (h : 0 ≤ x ∨ y ≤ 0) :
    max 0 (x+y) + max 0 (min x (-y)) = max 0 x + max 0 y := by
  rcases le_total x (-y) with a|a
  · rw [min_eq_left a,max_eq_left (by linarith : x+y ≤ 0),max_eq_left (show y ≤ 0 by
      rcases h with e|e <;> linarith),zero_add,add_zero]
  rw [min_eq_right a,max_eq_right (by linarith : 0 ≤ x+y),max_eq_right (show 0 ≤ x by
    rcases h with e|e <;> linarith)]
  rcases le_total 0 y with b|b
  · rw [max_eq_left (neg_nonpos.mpr b),max_eq_right b,add_zero]
  rw [max_eq_right (neg_nonneg.mpr b),max_eq_left b]
  ring

theorem cross1196 (h l u d e : ℝ) (hu : l < u) :
    ∀ᶠ S : ℝ in atTop, ∀ H ≥ S, ∀ r : ℝ, 0 < r →
    0 ≤ hinge1196 H (-h) l d r ∨ hinge1196 S h u e r ≤ 0 := by
  let m := (l+u)/2
  have h₁ : 0 < m-l := by unfold m; linarith
  have h₂ : 0 < u-m := by unfold m; linarith
  filter_upwards [eventually_ge_atTop h,eventually_ge_atTop (-h),
    eventually_ge_atTop ((h*m+d)/(m-l)),eventually_ge_atTop ((h*m-e)/(u-m))]
    with S ha hb ha' hb' H hH r hr
  unfold hinge1196
  rcases le_total m r with hmr|hmr
  · left
    have h₃ := (div_le_iff₀ h₁).mp (ha'.trans hH)
    have h₄ := mul_le_mul_of_nonneg_left hmr (sub_nonneg.mpr (ha.trans hH))
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hr]
    linarith only [h₃,h₄]
  right
  have h₃ := (div_le_iff₀ h₂).mp hb'
  have h₄ := mul_le_mul_of_nonneg_left hmr (by linarith only [hb] : 0 ≤ S+h)
  apply sub_nonpos.mpr
  rw [le_div_iff₀ hr]
  linarith only [h₃,h₄]

theorem hinges1196 (h l u α β c : ℝ) (hu : l < u) :
    ∀ᶠ S : ℝ in atTop, ∀ H ≥ S, ∀ r : ℝ, 0 < r →
      lidCost1196 H S h l u α β c r =
      max 0 (hinge1196 H (-h) l (α+c) r) + max 0 (hinge1196 S h u (β-c) r) := by
  filter_upwards [cross1196 h l u (α+c) (β-c) hu] with S he H hH r hr
  rw [← split1196 (he H hH r hr)]
  unfold lidCost1196 hinge1196
  refine congrArg₂ (· + ·) (congrArg (max 0) ?_) (congrArg (max 0) ?_)
  · ring
  rw [← min_sub_sub_right, ← min_sub_sub_right]
  exact congrArg₂ min (by ring) (by ring)

theorem one1196 {S D h l d C r : ℝ} (hl : 0 < l) (hr : 0 < r) (hd : S ≤ D)
    (hh : |h| + 2*|d|/l ≤ C) (hs : 2*C < S) :
    |max 0 (hinge1196 D h l d r) - max 0 (hinge1196 D h l 0 r) +
      (if l < r then d/r else 0)| ≤ strip953 S C l r := by
  have hh₀ := (le_add_of_nonneg_right (by positivity : 0 ≤ 2*|d|/l)).trans hh
  have hc := (abs_nonneg h).trans hh₀
  have hs₀ : 0 ≤ S := by linarith
  have hz : 0 ≤ D := hs₀.trans hd
  by_cases he : l ≤ 2*r
  · have hd' : |d| / r ≤ 2*|d|/l := by
      rw [div_le_div_iff₀ hr hl]
      nlinarith [mul_le_mul_of_nonneg_left he (abs_nonneg d)]
    have hx : |hinge1196 D h l d r - (D-D*l/r)| ≤ C := by
      rw [show hinge1196 D h l d r - (D-D*l/r) = h - d/r by unfold hinge1196; ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_div,abs_of_pos hr]
      exact (add_le_add_right hd' _).trans hh
    have hy : |hinge1196 D h l 0 r - (D-D*l/r)| ≤ C := by
      rw [show hinge1196 D h l 0 r - (D-D*l/r) = h by unfold hinge1196; ring]
      exact hh₀
    have h₁ := sign953 hc hs₀ hd hr hx
    have h₂ := sign953 hc hs₀ hd hr hy
    apply abs_le.mpr
    by_cases h₀ : l < r
    · simp only [ite_eq_left h₀] at h₁ h₂ ⊢
      have eq : hinge1196 D h l d r + d/r = hinge1196 D h l 0 r := by unfold hinge1196; ring
      constructor
      · linarith only [h₂,eq,le_max_right 0 (hinge1196 D h l d r)]
      linarith only [h₁,eq,le_max_right 0 (hinge1196 D h l 0 r)]
    simp only [ite_eq_right h₀] at h₁ h₂ ⊢
    constructor
    · linarith only [h₂,le_max_left 0 (hinge1196 D h l d r)]
    linarith only [h₁,le_max_left 0 (hinge1196 D h l 0 r)]
  have h₀ : ¬l < r := by linarith
  have hlo : 2*r < l := lt_of_not_ge he
  have hneg (e : ℝ) (hee : |e| ≤ |d|) : hinge1196 D h l e r ≤ 0 := by
    unfold hinge1196
    rw [sub_nonpos,le_div_iff₀ hr]
    have hm := (div_le_iff₀ hl).mp (show 2 * |d|/l ≤ C-|h| by linarith)
    have hD : C ≤ D := by linarith
    have hp : 0 ≤ D + h := by linarith [neg_le_abs h]
    nlinarith only [hm,hee,neg_le_abs e, mul_le_mul_of_nonneg_right hD hl.le,
      mul_le_mul_of_nonneg_left hlo.le hp,mul_le_mul_of_nonneg_right (le_abs_self h) hl.le]
  rw [ite_eq_right h₀,max_eq_left (hneg d le_rfl),max_eq_left (hneg 0 (by simp)),sub_self,
    add_zero,abs_zero]
  exact nonneg953 hc _ _ _

theorem error1196 (h l u α β c C : ℝ) (hl : 0 < l) (hu : l < u)
    (hc : |h| + 2*|α+c|/l ≤ C) (hd : |h| + 2*|β-c|/u ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ H ≥ S, ∀ r : ℝ, 0 < r →
    |lidCost1196 H S h l u α β c r - lidCost1196 H S h l u 0 0 0 r +
      ((if l < r then (α+c)/r else 0) + (if u < r then (β-c)/r else 0))| ≤
      strip953 S C l r + strip953 S C u r := by
  filter_upwards [hinges1196 h l u α β c hu,hinges1196 h l u 0 0 0 hu,
    eventually_gt_atTop (2*C)] with S h₁ h₂ hs H hH r hr
  rw [h₁ H hH r hr,h₂ H hH r hr,zero_add,sub_zero]
  have x := one1196 (h:=-h) (d:=α+c) hl hr hH (by rw [abs_neg]; exact hc) hs
  have y := one1196 (hl.trans hu) hr (le_refl S) hd hs
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le _ _).trans (add_le_add x y))
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lidCost1196
#print axioms Erdos366.Skeleton.Neutral.hinge1196
#print axioms Erdos366.Skeleton.Neutral.split1196
#print axioms Erdos366.Skeleton.Neutral.cross1196
#print axioms Erdos366.Skeleton.Neutral.hinges1196
#print axioms Erdos366.Skeleton.Neutral.one1196
#print axioms Erdos366.Skeleton.Neutral.error1196
