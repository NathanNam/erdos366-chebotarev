import SK740End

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


open Finset Erdos366.A6
variable {D : Type} [LinearOrder D] (s : Bands D) {u : ℝ} (hu : 0 < u)
set_option maxHeartbeats 2300000

def dilate757 : Bands D where
  a i := u * s.a i
  b i := u * s.b i
  width i := mul_lt_mul_of_pos_left (s.width i) hu
  side i := (s.side i).imp (mul_neg_of_pos_of_neg hu) (mul_pos hu)
  sep h := mul_lt_mul_of_pos_left (s.sep h) hu

local notation "s′" => dilate757 s hu

theorem ends757 (i : D) (z : ℂ) :
    s′.p i = u * s.p i ∧ s′.q i = u * s.q i ∧ s′.x z i = s.x z i := by
  have h : u * s.b i < 0 ↔ s.b i < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hu : u * s.b i < u * 0 ↔ _)
  simp only [Bands.p,Bands.q,Bands.x,dilate757,h]
  split <;> simp

variable [Fintype D]

theorem size757 : s′.r = u * s.r := by
  simp only [Bands.r,Bands.m,dilate757,mul_sum,mul_sub]

theorem products757 (i : D) : s′.F i = u * s.F i ∧ s′.Frev i = u * s.Frev i := by
  constructor
  · simp only [Bands.F,Bands.m,dilate757,← mul_sub,mul_div_mul_left _ _ hu.ne',mul_assoc]
  · simp only [Bands.Frev,Bands.m,dilate757,← mul_sub,mul_div_mul_left _ _ hu.ne',mul_assoc]

theorem cap757 : s′.cap = u * s.cap := by
  rw [Bands.cap,Bands.cap,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [(products757 s hu i).1]
  split <;> ring

theorem log757 : s′.P0 = u * s.P0 + u * Real.log u * s.r / 2 := by
  suffices 2 * s′.P0 = u * (2 * s.P0) + u * Real.log u * s.r by linarith only [this]
  rw [← s′.log_formula,← s.log_formula,Bands.r,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : 0 < s.Frev i := by
    rw [← s.reflect_F]
    exact s.reflect.F_pos _
  rw [(products757 s hu i).1,(products757 s hu i).2,
    Real.log_mul hu.ne' (s.F_pos i).ne',Real.log_mul hu.ne' h.ne']
  simp only [dilate757,Bands.m]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.dilate757
#print axioms Erdos366.Skeleton.Neutral.ends757
#print axioms Erdos366.Skeleton.Neutral.size757
#print axioms Erdos366.Skeleton.Neutral.products757
#print axioms Erdos366.Skeleton.Neutral.cap757
#print axioms Erdos366.Skeleton.Neutral.log757
