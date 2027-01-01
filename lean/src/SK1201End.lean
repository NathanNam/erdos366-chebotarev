import SK1200End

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


open Real Finset MeasureTheory Sensor Profile Asymptotic
set_option maxHeartbeats 12500000
set_option maxRecDepth 71000

def terminal1201 (H S A B q : ℝ) : Curve 0 :=
  ⟨H+S,A-q,fun _ => 0,fun _ => B+q⟩

def tent1201 (H S A B r : ℝ) :=
  min (H-A/r) (-S+B/r)

theorem minmax1201 (x y z : ℝ) :
    min (max x y) z = max (min x z) (min y z) := by
  rcases le_total x y with he|he
  · rw [max_eq_right he,max_eq_right (min_le_min he le_rfl)]
  rw [max_eq_left he,max_eq_left (min_le_min he le_rfl)]

theorem cap1201 (H S A B q r : ℝ) (hr : 0 < r) (hb : 0 ≤ B+q) :
    (terminal1201 H S A B q).cap r = max 0 (tent1201 H S A B r + (S+q/r)) := by
  rw [Curve.cap,Curve.lid_eq]
  change min (max 0 (H+S-(A-q)/r)) (0+(B+q)/r) = _
  rw [zero_add,tent1201,← min_add_add_right,
    show H-A/r+(S+q/r) = H+S-(A-q)/r by ring,
    show -S+B/r+(S+q/r) = (B+q)/r by ring, minmax1201,
    min_eq_left (div_nonneg hb hr.le)]

theorem tap1201 {x y z : ℝ} (h : 0 ≤ y) :
    max 0 (max 0 (x+z) - y) = max 0 (x+z-y) := by
  rw [← max_sub_sub_right,← max_assoc,max_eq_left (by linarith : 0-y ≤ 0)]

theorem listen1201 (H S A B q h c r : ℝ) (hr : 0 < r) (hb : 0 ≤ B+q)
    (hh : 0 ≤ h+S) (hd : 0 ≤ c+q) :
    listen (h+S) (c+q) (terminal1201 H S A B q).cap r =
      max 0 (tent1201 H S A B r - h - c/r) := by
  rw [listen,cap1201 H S A B q r hr hb,tap1201 (add_nonneg hh (div_nonneg hd hr.le))]
  congr 1
  ring

theorem residual1201 (H S A B q r : ℝ) (hr : 0 < r) (hb : 0 ≤ B+q) :
    (terminal1201 H S A B q).resid r = max 0 (H+S-(A+B)/r) := by
  rw [Curve.resid_eq,Curve.lid_eq]
  change max 0 (max 0 (H+S-(A-q)/r) - (0+(B+q)/r)) = _
  rw [zero_add,← max_sub_sub_right,← max_assoc, max_eq_left
    (by linarith [div_nonneg hb hr.le] : 0-(B+q)/r ≤ 0)]
  congr 1
  ring

theorem price1201 (H S h l u α β c q r : ℝ) (hr : 0 < r) (hb : 0 ≤ S*u+β+q)
    (hh : 0 ≤ h+S) (hd : 0 ≤ c+q) :
    let t := terminal1201 H S (H*l+α) (S*u+β) q
    t.resid r + listen (h+S) (c+q) t.cap r = lidCost1196 H S h l u α β c r := by
  dsimp only
  rw [residual1201 _ _ _ _ _ _ hr hb,listen1201 _ _ _ _ _ _ _ _ hr hb hh hd]
  rfl

theorem depth1201 (H S h a l u α β c q r : ℝ) (hr : 0 < r) (hb : 0 ≤ S*u+β+q)
    (hh : 0 ≤ h+S) (hd : 0 ≤ c+q) (ha : 0 ≤ a+S) (hq : 0 ≤ q) :
    let t := terminal1201 H S (H*l+α) (S*u+β) q
    listen (a+S) q (fun x => min (t.cap x) (h+S+(c+q)/x)) r =
      clipped1198 H S h a l u α β c r := by
  dsimp only
  rw [listen,cap1201 _ _ _ _ _ _ hr hb,minmax1201,
    min_eq_left (add_nonneg hh (div_nonneg hd hr.le)),
    show h+S+(c+q)/r = h+c/r+(S+q/r) by ring,min_add_add_right,
    tap1201 (add_nonneg ha (div_nonneg hq hr.le))]
  unfold clipped1198 tent1201
  congr 1
  ring

theorem below1201 {a l h C : ℝ} (hl : 0 < l) (hh : h + 2*C/l ≤ a)
    {c r : ℝ} (hc : |c| ≤ C) (hr : 0 < r) (hr' : l ≤ 2*r) :
    h+c/r ≤ a := by
  have he := (abs_nonneg c).trans hc
  refine le_trans (add_le_add le_rfl ?_) hh
  rw [div_le_div_iff₀ hr hl]
  nlinarith only [mul_le_mul_of_nonneg_left hr' he,
    mul_le_mul_of_nonneg_right ((le_abs_self c).trans hc) hl.le]

theorem exterior1201 (B : Band) (a h α C : ℝ) (hh : h + 2*C/B.lo ≤ a) :
    ∀ᶠ S : ℝ in atTop, ∀ H ≥ S, ∀ β c, |c| ≤ C → ∀ r, 0 < r →
      clipped1198 H S h a B.lo B.hi α β c r = 0 := by
  filter_upwards [eventually_ge_atTop (2*(|a|+2*|α|/B.lo))] with S hS H hH β c hc r hr
  apply max_eq_left
  apply sub_nonpos.mpr
  rcases lt_or_ge (2*r) B.lo with he|he
  · exact (min_le_left ..).trans ((min_le_left ..).trans
      (before1198 B.pos hr he (hS.trans hH) le_rfl))
  exact (min_le_right ..).trans (below1201 B.pos hh hc hr he)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.terminal1201
#print axioms Erdos366.Skeleton.Neutral.tent1201
#print axioms Erdos366.Skeleton.Neutral.minmax1201
#print axioms Erdos366.Skeleton.Neutral.cap1201
#print axioms Erdos366.Skeleton.Neutral.tap1201
#print axioms Erdos366.Skeleton.Neutral.listen1201
#print axioms Erdos366.Skeleton.Neutral.residual1201
#print axioms Erdos366.Skeleton.Neutral.price1201
#print axioms Erdos366.Skeleton.Neutral.depth1201
#print axioms Erdos366.Skeleton.Neutral.below1201
#print axioms Erdos366.Skeleton.Neutral.exterior1201
