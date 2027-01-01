import SK802End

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


open Finset Real Erdos366.Register
set_option maxHeartbeats 3400000
set_option maxRecDepth 21000
variable {k : ℕ} (s : Spacing.Data k) {u : ℝ} (hu : 0 < u)

def stretch805 : Spacing.Data k where
  a i := u * s.a i
  b i := u * s.b i
  width i := mul_lt_mul_of_pos_left (s.width i) hu
  side i := (s.side i).imp (mul_neg_of_pos_of_neg hu) (mul_pos hu)
  ordered i j e := mul_le_mul_of_nonneg_left (s.ordered i j e) hu.le

local notation "s₁" => stretch805 s hu

theorem endpoints805 (i : Fin k) :
    (s₁).p i = u * s.p i ∧ (s₁).q i = u*s.q i ∧ ∀ z, (s₁).x z i = s.x z i := by
  have ht : u * s.b i < 0 ↔ s.b i < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hu : u * s.b i < u * 0 ↔ _)
  simp only [Spacing.Data.p,Spacing.Data.q,Spacing.Data.x,stretch805,ht]
  split <;> simp

theorem size805 : (s₁).r = u * s.r := by
  simp only [Spacing.Data.r,Spacing.Data.m,stretch805,mul_sum,mul_sub]

include hu

theorem xlog805 (x : ℝ) :
    u*x * log (u*x) = u*(x * log x) + u * log u * x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [log_mul hu.ne' hx]
  ring

theorem raw805 (a b : ℝ) : rawOne (u*a,u*b) = u * rawOne (a,b) := by
  simp only [rawOne,← mul_sub,xlog805 hu]
  ring

theorem cross805 {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    rawBetween (u*a,u*b) (u*c,u*d) = u * rawBetween (a,b) (c,d) := by
  simp only [rawBetween,← mul_sub,abs_mul,abs_of_pos hu,abs_of_nonneg (sub_nonneg.mpr hbc),
    abs_of_nonneg (sub_nonneg.mpr (hbc.trans hcd)),
    abs_of_nonneg (sub_nonneg.mpr (hab.trans hbc)),
    abs_of_nonneg (sub_nonneg.mpr ((hab.trans hbc).trans hcd)),xlog805 hu]
  ring

theorem interaction805 : interaction802 s₁ = u * interaction802 s := by
  have hp (i j : Fin k) (h : i < j) :
      rawBetween (interval802 s₁ i) (interval802 s₁ j) =
        u * rawBetween (interval802 s i) (interval802 s j) :=
    cross805 hu (s.width i).le (order784 s h) (s.width j).le
  have he (i j : Fin k) :
      (if i = j then (0:ℝ) else rawBetween (interval802 s₁ i) (interval802 s₁ j)) =
      u * (if i = j then 0 else rawBetween (interval802 s i) (interval802 s j)) := by
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_right h.ne,ite_eq_right h.ne,hp i j h]
    · subst j; simp
    rw [ite_eq_right h.ne',ite_eq_right h.ne',rawSymm, hp j i h,rawSymm (interval802 s j)]
  have hone (i : Fin k) : rawOne ((s₁).q i,(s₁).p i) = u * rawOne (s.q i,s.p i) := by
    rw [(endpoints805 s hu i).1,(endpoints805 s hu i).2.1,raw805 hu]
  simp only [interaction802,hone,he,← mul_sum]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.stretch805
#print axioms Erdos366.Skeleton.Neutral.endpoints805
#print axioms Erdos366.Skeleton.Neutral.size805
#print axioms Erdos366.Skeleton.Neutral.xlog805
#print axioms Erdos366.Skeleton.Neutral.raw805
#print axioms Erdos366.Skeleton.Neutral.cross805
#print axioms Erdos366.Skeleton.Neutral.interaction805
