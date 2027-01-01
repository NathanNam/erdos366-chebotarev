import SK175Law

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
set_option maxHeartbeats 5200000

def two1157 (q p t u L₀ : ℝ) :=
  (rawOne (q,p) + rawOne (t,u) -
    (rawBetween (q,p) (t,u) + rawBetween (t,u) (q,p))/2)/2 +
    ((p-q)+(u-t))/2 * L₀

theorem oneScale1157 {s q p : ℝ} (hs : 0 < s) (hq : 0 < q) (hp : q < p) :
    rawOne (s*q,s*p) = s * rawOne (q,p) := by
  unfold rawOne
  dsimp only
  rw [← mul_sub,log_mul hs.ne' (hq.trans hp).ne',log_mul hs.ne' hq.ne',
    log_mul hs.ne' (sub_pos.mpr hp).ne']
  ring

theorem distScale1157 {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    |s*x-s*y| * log |s*x-s*y| =
      s * (|x-y| * log |x-y|) + s * log s * |x-y| := by
  rw [← mul_sub,abs_mul,abs_of_pos hs]
  by_cases he : x-y = 0
  · simp [he]
  rw [log_mul hs.ne' (abs_ne_zero.mpr he)]
  ring

theorem crossScale1157 {s : ℝ} (hs : 0 < s) (q p t u : ℝ) :
    rawBetween (s*q,s*p) (s*t,s*u) =
      s * rawBetween (q,p) (t,u) +
        s * log s * (|u-q| - |u-p| - |t-q| + |t-p|) := by
  simp only [rawBetween,distScale1157 hs]
  ring

theorem twoScale1157 {s q p t u : ℝ} (hs : 0 < s)
    (hq : 0 < q) (ht : q < t) (hp : t < p) (hu : p < u) (L₀ : ℝ) :
    two1157 (s*q) (s*p) (s*t) (s*u) L₀ =
      s * (two1157 q p t u L₀ - (p-t)*log s) := by
  have h₀ := ht.trans hp
  unfold two1157
  rw [oneScale1157 hs hq h₀,oneScale1157 hs (hq.trans ht) (hp.trans hu),
    crossScale1157 hs,crossScale1157 hs]
  rw [abs_of_pos (sub_pos.mpr (h₀.trans hu)),abs_of_pos (sub_pos.mpr hu),
    abs_of_pos (sub_pos.mpr ht),abs_of_neg (sub_neg.mpr hp),
    abs_of_pos (sub_pos.mpr hp),abs_of_neg (sub_neg.mpr hu),
    abs_of_neg (sub_neg.mpr ht),abs_of_neg (sub_neg.mpr (h₀.trans hu))]
  ring

theorem overlap1157 {q p t u : ℝ} (hq : 0 < q) (ht : q < t)
    (hp : t < p) (hu : p < u) (L₀ : ℝ) :
    ∀ᶠ s : ℝ in atTop, two1157 (s*q) (s*p) (s*t) (s*u) L₀ < 0 := by
  have hd := sub_pos.mpr hp
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (two1157 q p t u L₀/(p-t)))]
    with s hs he
  rw [twoScale1157 hs hq ht hp hu]
  exact mul_neg_of_pos_of_neg hs (sub_neg.mpr ((div_lt_iff₀' hd).mp he))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.two1157
#print axioms Erdos366.Skeleton.Neutral.oneScale1157
#print axioms Erdos366.Skeleton.Neutral.distScale1157
#print axioms Erdos366.Skeleton.Neutral.crossScale1157
#print axioms Erdos366.Skeleton.Neutral.twoScale1157
#print axioms Erdos366.Skeleton.Neutral.overlap1157
