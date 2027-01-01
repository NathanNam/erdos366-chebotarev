import CostTangentCore
import UnitCeiling

/-! A local decrease at exact differential depth c-1. The central
    plateau between reciprocal breakpoints saves r/c in the usual case.
    The small-depth boundary at form 3 uses the left endpoint instead. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Profile366 Fontaine93 Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {c w r : ℝ} {p : Nat.Primes}

private theorem cost_reciprocal (hc : 3 ≤ c) (hr : 0 < r)
    (hl : 4/15*(c+1) ≤ r*c) (hu : r*(c+1) ≤ 4/5*c) :
    bands (G c) (H c (c-1)) w ≤ (2*r-7/15)*c - r/c + rateLog r*w := by
  have hc' : 0 < c := by linarith
  have h₁ : 0 < c+1 := by linarith
  have hm : r*c/(c+1) ≤ r*(c+1)/c := by
    rw [div_le_div_iff₀ h₁ hc']
    nlinarith only [hr,mul_pos hr hc']
  have he : (r*c/(c+1))*(r*(c+1)/c) = r*r := by field_simp
  have ht := tangent_plateau c w ((le_div_iff₀ h₁).mpr hl) hm ((div_le_iff₀ hc').mpr hu) hr he
  refine ht.trans (le_of_eq ?_)
  field_simp
  ring

private theorem cost_boundary (hc : 3 ≤ c) (hu : c ≤ 5)
    (hr : 2*r-7/15 = 0.19961) :
    bands (G c) (H c (c-1)) w ≤ (2*r-7/15)*c - 0.299/c + rateLog r*w := by
  have hc' : 0 < c := by linarith
  have he : r = (0.19961 + 7/15)/2 := by linarith only [hr]
  subst r
  let r := (0.19961 + 7/15:ℝ)/2
  let u := r*r/(4/15)
  have ht := tangent_plateau (l:=4/15) (u:=u) (r:=r) c w le_rfl
    (by norm_num [u,r]) (by norm_num [u,r]) (by norm_num [r]) (by unfold u; ring)
  apply le_trans ht
  apply add_le_add_left
  rw [le_sub_comm,div_le_iff₀ hc']
  dsimp only [u,r]
  nlinarith only [hc,hu,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hu)]

theorem cost_tangent (f : Flag) (hf : f.form=1 ∨ f.form=3) (hc : 3 ≤ c) (hw : 0 ≤ w) :
    bands (G c) (H c (c-1)) w - w*flagHeight f ≤
      rate f*c - (if f.form=1 then 0.438 else 0.299)/c := by
  have hs : flagHeight f < Bsource/2 := (below_cutoff_iff f).mpr (by omega)
  obtain ⟨r,hl,_,hr,hfee⟩ := rate_tangent f hs
  have hrp : 0 < r := by linarith only [hl]
  have hc' : 0 < c := by linarith
  have he : bands (G c) (H c (c-1)) w ≤
      (2*r-7/15)*c - (if f.form=1 then 0.438 else 0.299)/c + rateLog r*w := by
    rcases hf with hf|hf
    · rw [ite_eq_left hf]
      rw [rate,ite_eq_left hf] at hr
      have h := congrArg (fun x => x*c) hr
      have ht := cost_reciprocal (w:=w) hc hrp
        (by linarith only [h,hc]) (by linarith only [h,hc,hr])
      exact ht.trans (add_le_add_left (sub_le_sub_left
        (div_le_div_of_nonneg_right (by linarith only [hr]) hc'.le) _) _)
    · have hne : f.form ≠ 1 := by omega
      rw [ite_eq_right hne]
      rw [rate,ite_eq_right hne,ite_eq_left hf] at hr
      rcases le_total c 5 with hsmall|hbig
      · exact cost_boundary hc hsmall hr
      have h := congrArg (fun x => x*c) hr
      have ht := cost_reciprocal (w:=w) hc hrp
        (by linarith only [h,hbig]) (by linarith only [h,hbig,hr])
      exact ht.trans (add_le_add_left (sub_le_sub_left
        (div_le_div_of_nonneg_right (by linarith only [hr]) hc'.le) _) _)
  rw [hr] at he
  linarith only [he,mul_le_mul_of_nonneg_right hfee hw]

theorem cost_net {t : Test p} (hp : 5 ≤ p.val) (hf : t.f.form=1 ∨ t.f.form=3)
    (hc : 3 ≤ c) (hs : VExact p.val t.s c)
    (hd : VExact p.val ((prism p).D t.s) (c-1)) (hw : 0 ≤ t.w) (hm : t.middle=false) :
    net t ≤ (rate t.f*c - (if t.f.form=1 then 0.438 else 0.299)/c) * Real.log p.val := by
  rw [net,D,ite_eq_right (by simp [hm]),largeExact (prism p) hp (by linarith) hs hw hd.bound (Or.inr hd)]
  exact mul_le_mul_of_nonneg_right (cost_tangent t.f hf hc hw) (Real.log_natCast_nonneg _)

end
end Global366
#print axioms Global366.cost_tangent
#print axioms Global366.cost_net
