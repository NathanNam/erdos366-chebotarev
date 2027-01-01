import P13End

namespace Erdos366.Prices.Interp

open Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {A : Type} [Field A] [CharZero A] {v : FinPlace ℚ}

/-- Prices 1181–1182. The logarithms contain a nonzero rational line.
Adapted to unrestricted pairs from the argument in Beal/Gauss/Box.lean. -/
theorem local_dense [IsAlgClosed A] {t : ℝ} (ht : 0 < t) (q : LocalPair A v t) :
    DenseRange (fun x : Aˣ => Real.log (q.av x)) := by
  obtain ⟨y,hy⟩ := v.place.isNontrivial.exists_abv_gt_one
  let a := (y : A)
  have ha : 1 < q.av a := by
    rw [q.powered, show q.place a = v.abv y from q.over y]
    exact Real.one_lt_rpow hy ht
  let b := Real.log (q.av a)
  have sur : Function.Surjective (· * b) :=
    fun x => ⟨_, div_mul_cancel₀ x (Real.log_pos ha).ne'⟩
  apply (sur.denseRange.comp Rat.denseRange_cast
    (continuous_id'.mul continuous_const)).mono
  rintro _ ⟨r,rfl⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a r.den_pos
  have nz : z ≠ 0 := by
    rintro rfl
    rw [← hz, zero_pow r.den_ne_zero, map_zero] at ha
    exact not_lt_of_ge zero_le_one ha
  refine ⟨Units.mk0 (z ^ r.num) (zpow_ne_zero _ nz), ?_⟩
  change Real.log (q.av (z ^ r.num)) = (r : ℝ) * Real.log (q.av a)
  rw [← hz, map_pow, Real.log_pow, map_zpow₀, Real.log_zpow, Rat.cast_def]
  have : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  field_simp

/-- At scales in (0,1], one denominator gives an upper bound uniform in
the choice of the place over the fixed rational prime and in the scale. -/
theorem local_bound [Algebra.IsAlgebraic ℚ A] (v : FinPlace ℚ) :
    ∃ f : A → ℝ, ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ (q : LocalPair A v t) (x : A), q.av x ≤ f x := by
  have den (x : A) : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : A) * x) := by
    simpa only [zsmul_eq_mul] using
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ A).mpr
        (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)).exists_integral_multiple
  choose d hd hi using den
  refine ⟨fun x => (v.abv (d x))⁻¹, ?_⟩
  intro t _ ht q x
  have hp := v.abv.pos (show (d x : ℚ) ≠ 0 by exact_mod_cast hd x)
  have hq : q.place (d x) = v.abv (d x) := by
    simpa only [Rat.cast_intCast] using q.over (d x)
  have h1 : v.abv (d x) ≤ 1 := hq ▸
    (abv_le_one_of_isIntegral q.ultra (isIntegral_intCast (d x)))
  have hb := abv_le_one_of_isIntegral q.price.ultra (hi x)
  rw [map_mul, q.powered (d x), hq] at hb
  dsimp only
  rw [← one_div]
  apply (le_div_iff₀' hp).mpr
  exact (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_le_one hp.le h1 ht)
    (q.av.nonneg x)).trans hb

end Erdos366.Prices.Interp
