import CostReverse

/-! The opposite inequality for every real weight on the chosen line.
    Together with the grid witnesses this confines the optimal loss
    on that line to at most two millionths of a depth unit. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Profile366 Fontaine93 Finset Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Nat.Primes} {t : Test p}

private theorem plateau_test (f : Flag) {l u w : ℝ} (hl : 4/15 ≤ l)
    (hlu : l ≤ u) (hu : u ≤ 4/5) (hw : 0 ≤ w)
    (h : (15/16)^2 * ((16/75)/(l*u))^4 ≤ (4/3)*(f.form:ℝ)^2) :
    bands (G 3) (H 3 2) w - w*flagHeight f ≤ (l+u-7/15)*3 - (u-l) := by
  have h₁ : 0 < l := by linarith
  have h₂ := h₁.trans_le hlu
  let r := Real.sqrt (l*u)
  have hr : 0 < r := by unfold r; positivity
  have he : l*u = r*r := (Real.mul_self_sqrt (mul_pos h₁ h₂).le).symm
  have ht := tangent_plateau 3 w hl hlu hu hr he
  rw [show (3:ℝ)-1=2 by norm_num] at ht
  have hc : rateLog r ≤ flagHeight f := by
    have heq : ((4/5)/r)/(r/(4/15)) = (16/75)/(l*u) := by
      rw [he]
      field_simp
      ring
    rw [rateLog_eq hr,heq,show (1/(4/5:ℝ))/((4/15)/(1/5))=15/16 by norm_num,flagHeight,f.height]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) h) (by norm_num)
  linarith only [ht,mul_le_mul_of_nonneg_right hc hw]

theorem cost_three_upper (f : Flag) (hf : f.form=1 ∨ f.form=3) {w : ℝ} (hw : 0 ≤ w) :
    bands (G 3) (H 3 2) w - w*flagHeight f ≤
      rate f*3 - (if f.form=1 then 0.150469 else 0.099805) := by
  rcases hf with h|h
  · refine le_trans (plateau_test f (l:=1.24008037/4) (u:=1.24008037/2)
      (by norm_num) (by norm_num) (by norm_num) hw (by norm_num [h])) ?_
    norm_num [rate,h]
  · refine le_trans (plateau_test f (l:=4/15) (u:=0.83235830/2)
      le_rfl (by norm_num) (by norm_num) hw (by norm_num [h])) ?_
    norm_num [rate,h]

theorem cost_net_three (hp : 5 ≤ p.val) (hf : t.f.form=1 ∨ t.f.form=3)
    (hs : VExact p.val t.s 3) (hd : VExact p.val ((prism p).D t.s) 2)
    (hw : 0 ≤ t.w) (hm : t.middle=false) :
    net t ≤ (rate t.f*3 - (if t.f.form=1 then 0.150469 else 0.099805)) * Real.log p.val := by
  rw [net,D,ite_eq_right (by simp [hm]),largeExact (prism p) hp (by norm_num) hs hw hd.bound (Or.inr hd)]
  exact mul_le_mul_of_nonneg_right (cost_three_upper t.f hf hw) (Real.log_natCast_nonneg _)

end
end Global366
#print axioms Global366.cost_three_upper
#print axioms Global366.cost_net_three
