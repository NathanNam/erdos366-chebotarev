import SK757End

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


open Finset Erdos366.A6 Real

def head758 (x : ℝ) := x * (log x - eulerMascheroniConstant)/2

theorem scale758 {u x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    head758 (u*x) = u * head758 x + u * log u * x / 2 := by
  rw [head758,head758,log_mul hu.ne' hx.ne']
  ring

variable {D : Type} [LinearOrder D] (s : Bands D) {u Y : ℝ}

theorem ends758 (i : D) : 0 < s.p i ∧ 0 < s.q i ∧ s.p i - s.q i = s.m i := by
  unfold Bands.p Bands.q Bands.m
  split
  · next h => exact ⟨neg_pos.mpr ((s.width i).trans h),neg_pos.mpr h,by ring⟩
  · next h =>
      have ha := (s.side i).resolve_left h
      exact ⟨ha.trans (s.width i),ha,rfl⟩

variable [Fintype D]

def rate758 (Y V : ℝ) :=
    (∑ i, (head758 (s.p i) - head758 (s.q i))) - s.P0 +
    s.r * log Y + (s.r * V + s.cap)/(2*Y^2)

theorem balance758 (hu : 0 < u) :
    ∑ i, (head758 (u * s.p i) - head758 (u * s.q i)) =
    u * ∑ i, (head758 (s.p i) - head758 (s.q i)) + u * log u * s.r / 2 := by
  rw [Bands.r,mul_sum,mul_sum,sum_div,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [scale758 hu (ends758 s i).1,scale758 hu (ends758 s i).2.1,← (ends758 s i).2.2]
  ring

theorem step758 (hu : 0 < u) (hy : 0 < Y) (V : ℝ) :
    let b := dilate757 s (div_pos hu (pow_pos hy 2))
    (∑ i, (head758 (u * s.p i) - head758 (u * s.q i))) +
      ((b.r * V + b.cap)/2 - Y^2 * b.P0) = u * rate758 s Y V := by
  dsimp only
  rw [balance758 s hu,size757,cap757,log757,log_div hu.ne' (pow_pos hy 2).ne',
    log_pow,rate758]
  push_cast
  field_simp
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.head758
#print axioms Erdos366.Skeleton.Neutral.scale758
#print axioms Erdos366.Skeleton.Neutral.ends758
#print axioms Erdos366.Skeleton.Neutral.rate758
#print axioms Erdos366.Skeleton.Neutral.balance758
#print axioms Erdos366.Skeleton.Neutral.step758
