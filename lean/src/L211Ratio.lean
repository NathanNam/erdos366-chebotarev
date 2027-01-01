import B211Assemble

namespace Erdos366.Prices.LocalCost

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws Erdos366.Prices.Torus
open NumberField MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K A X : Type} [Field K] [NumberField K] [Field A] [CharZero A] [Finite X]
variable {G : Functional circleWidth (trivAV A)} {ρ : PairLaws A}
variable {t : ℝ} {u : FinPlace ℚ}

/-- The price of a scaled tensor uses the powered absolute value.
The restricted place on K itself is unpowered. -/
theorem scalar_effect {q : LocalPair A u t} (i : K →+* A) (w : FinPlace K)
    (hw : ∀ x, q.place (i x) = w.abv x) (L : Layout Plane X)
    {c : K} {Y : X → K} (hc : c ≠ 0) (hy : Y ≠ 0) :
    q.price.real L ((i c) • (i ∘ Y)) =
      t * Real.log (w.abv c) + q.price.real L (i ∘ Y) := by
  rw [real_smul _ L ((_root_.map_ne_zero i).mpr hc) (Cut.embed_ne i hy), q.powered, hw,
    Real.log_rpow (w.abv.pos hc)]

/-- A single denominator clearing Y gives a price bound for every
nonzero scalar multiple of Y on the support of the prime law. -/
theorem ratio (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ) (ht : 0 < t)
    {q : LocalPair A u t} (hq : q ∈ (induced ρ ht u : Measure (LocalPair A u t)).support)
    (i : K →+* A) (w : FinPlace K) (hw : ∀ x, q.place (i x) = w.abv x)
    (L : Layout Plane X) {b c : K} {Y : X → K} (hb : b ≠ 0) (hc : c ≠ 0)
    (hy : Y ≠ 0) (hint : ∀ x, IsIntegral ℤ (b * Y x)) :
    q.price.real L ((i c) • (i ∘ Y)) ≤ (planar G (trivAV_ultra A)).real L (i ∘ Y) +
      t * (Real.log (w.abv c) - Real.log (w.abv b)) := by
  have hib : i b ≠ 0 := (_root_.map_ne_zero i).mpr hb
  have hiy := Cut.embed_ne i hy
  have h := supported_constant hi hd ht hq L _ (smul_ne_zero hib hiy) (by
    intro x
    change IsIntegral ℤ (i b * i (Y x))
    rw [← map_mul]
    exact (hint x).map i.toIntAlgHom)
  rw [scalar_effect i w hw L hb hy, real_smul _ L hib hiy, trivAV_eq_one hib,
    Real.log_one, zero_add] at h
  rw [scalar_effect i w hw L hc hy, mul_sub]
  linarith only [h]

end
end Erdos366.Prices.LocalCost
