import SK1478End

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


open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

variable {N M : ℕ} {Y Z : ℝ}

def sq1479 (y h : ℝ) := y^2 + 2*h^2 + h*sqrt (2*y^2+4*h^2)

theorem root1479 {y h : ℝ} (hy : 0 < y) (hh : 0 ≤ h) :
    0 < sq1479 y h ∧
      y^2 + h*(sqrt (2*sq1479 y h + h^2) + h) = sq1479 y h := by
  have he : sqrt (2*sq1479 y h + h^2) = sqrt (2*y^2+4*h^2) + h := by
    have hr := sq_sqrt (show 0 ≤ 2*y^2+4*h^2 by positivity)
    rw [← sqrt_sq (show 0 ≤ sqrt (2*y^2+4*h^2) + h by positivity)]
    refine congrArg sqrt ?_
    unfold sq1479
    linarith only [hr]
  rw [he]
  unfold sq1479
  exact ⟨by positivity,by ring⟩

theorem fixed1479 (N : ℕ) (Y : ℝ) (hm : 0 < M) {y : ℝ}
    (hy : 0 < y) (he : 1 + Y^2 = y^2) :
    optimum1477 N Y ≤ log ((M:ℝ) * sq1479 y (((N-1)/M : ℕ):ℝ)) := by
  let h : ℝ := ((N-1)/M : ℕ)
  obtain ⟨hp,hs⟩ := root1479 hy (show 0 ≤ h by unfold h; positivity)
  refine (bounds1477 N Y hm (sqrt_pos.mpr hp)).2.trans_eq ?_
  change log (M * (sqrt (sq1479 y h))^2) + (1+Y^2+h*
    (sqrt (2*(sqrt (sq1479 y h))^2+h^2)+h))/(sqrt (sq1479 y h))^2 - 1 =
      log (M * sq1479 y h)
  rw [sq_sqrt hp.le,he,hs,div_self hp.ne',add_sub_cancel_right]

theorem many1479 (hN : 0 < N) (Y : ℝ) :
    optimum1477 N Y ≤ log ((N:ℝ) * (1+Y^2)) := by
  have hp : 0 < 1+Y^2 := by positivity
  have h := fixed1479 N Y hN (sqrt_pos.mpr hp) (sq_sqrt hp.le).symm
  simpa only [Nat.div_eq_of_lt (show N-1 < N by omega),Nat.cast_zero,
    sq1479,sq_sqrt hp.le,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero] using h

theorem one1479 (N : ℕ) (Y : ℝ) :
    optimum1477 N Y ≤ log (sq1479 (sqrt (1+Y^2)) ((N-1:ℕ):ℝ)) := by
  have hp : 0 < 1+Y^2 := by positivity
  simpa only [Nat.div_one,Nat.cast_one,one_mul] using
    fixed1479 N Y (show (0:ℕ) < 1 by decide) (sqrt_pos.mpr hp) (sq_sqrt hp.le).symm


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sq1479
#print axioms Erdos366.Skeleton.Neutral.root1479
#print axioms Erdos366.Skeleton.Neutral.fixed1479
#print axioms Erdos366.Skeleton.Neutral.many1479
#print axioms Erdos366.Skeleton.Neutral.one1479
