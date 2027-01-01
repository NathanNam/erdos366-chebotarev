import SK226End
import H57Deform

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


open PowerPrice

/-- Each power sensor has the Hermite penalty at its own mass, including
the separately normalized index zero. -/
theorem pen250 (m : ℝ) (b k : ℕ) (hb : 0 < b) (hm : 0 < m) :
    pen m b k = Erdos366.Hermite.penalty (-(Real.log m)/2) (k / (b:ℝ)) := by
  rcases k.eq_zero_or_pos with h | h
  · subst k
    simp [Erdos366.Hermite.penalty_zero]
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr h
  rw [pen, Erdos366.Hermite.penalty, Real.log_mul hb'.ne' hm.ne',
    Real.log_div hk'.ne' hb'.ne']
  calc
    _ = (k:ℝ)/(2*b) * max (Real.log k - (Real.log b + Real.log m) - 1) 0 := by
      rw [max_comm]
      ring
    _ = _ := by
      rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
      congr 1
      ring

variable {S X : Type} {ι : S → Type} [Fintype S]

/-- The exact joint attenuation for a tuple of sensor indices. In the
zero-index branch the marker is the unit, independently of its coordinate. -/
theorem markers250 (z : Var X ι → ℂ) (m : S → ℝ) (b : ℕ) (hb : 0 < b)
    (hm : ∀ s, 0 < m s)
    (hz : ∀ (s : S) (k : Fin (Nat.card X)),
      ‖z (.inr (s,k))‖ = Real.exp (-(b:ℝ) * pen (m s) b k.val))
    (k : S → Fin (Nat.card X)) :
    ‖∏ s, PowerPrice.mark z s (k s)‖ = Real.exp (-(b:ℝ) * ∑ s,
      Erdos366.Hermite.penalty (-(Real.log (m s))/2) ((k s).val / (b:ℝ))) := by
  rw [norm_prod, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [← pen250 (m s) b _ hb (hm s), PowerPrice.mark]
  split
  · rename_i h
    simp [h]
  · exact hz s (k s)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pen250
#print axioms Erdos366.Skeleton.Neutral.markers250
