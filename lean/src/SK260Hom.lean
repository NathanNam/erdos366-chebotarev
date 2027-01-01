import SK259End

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


/-- Single-interval rescaling. The three logarithmic scale terms cancel. -/
theorem oneHom260 {u q m : ℝ} (hu : 0 < u) (hq : 0 < q) (hm : 0 < m) :
    rawOne (u*q,u*q+u*m) = u * rawOne (q,q+m) := by
  simp only [rawOne,add_sub_cancel_left]
  rw [← mul_add,Real.log_mul hu.ne' (add_pos hq hm).ne',
    Real.log_mul hu.ne' hq.ne',Real.log_mul hu.ne' hm.ne']
  ring

/-- Joint rescaling of two reflected intervals. -/
theorem reflectHom260 {u q t m n : ℝ} (hu : 0 < u) (hq : 0 < q) (ht : 0 < t)
    (hm : 0 < m) (hn : 0 < n) :
    rawBetween (u*q,u*q+u*m) (-(u*t+u*n),-(u*t)) =
      u * rawBetween (q,q+m) (-(t+n),-t) := by
  have hh := add_pos hq ht
  rw [reflect241,reflect241 q t m n,
    cross241 (mul_pos hu hm) (mul_pos hu hn) (add_pos (mul_pos hu hq) (mul_pos hu ht)),
    cross241 hm hn hh]
  simp only [← mul_add]
  rw [Real.log_mul hu.ne' (add_pos (add_pos hh hm) hn).ne',
    Real.log_mul hu.ne' hh.ne', Real.log_mul hu.ne' (add_pos hh hm).ne',
    Real.log_mul hu.ne' (add_pos hh hn).ne']
  ring

/-- The entire two-slot bound, including the terminal correction,
is homogeneous in the endpoints. The signal cap is unchanged. -/
theorem hom260 {u q t m n : ℝ} (hu : 0 < u) (hq : 0 < q) (ht : 0 < t)
    (hm : 0 < m) (hn : 0 < n) (y : ℝ) :
    target259 (u*q) (u*t) (u*m) (u*n) y + terminal259 (u*q) (u*t) =
    u * (target259 q t m n y + terminal259 q t) := by
  unfold target259 terminal259
  rw [oneHom260 hu hq hm, oneHom260 hu ht hn, reflectHom260 hu hq ht hm hn]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oneHom260
#print axioms Erdos366.Skeleton.Neutral.reflectHom260
#print axioms Erdos366.Skeleton.Neutral.hom260
