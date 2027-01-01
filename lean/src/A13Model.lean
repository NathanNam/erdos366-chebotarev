import ACReturn
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-! Existence of genuinely nontrivial p-adic examples from the existing
finite product formula, using just the unit test tensor. -/
namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- A place above a prescribed number-field place at any positive scale.
Only existence is asserted. No simultaneous expectation bound is used. -/
theorem sample_at {K A : Type} [Field K] [NumberField K] [Field A]
    {H : ColdPrice A} (hH : H.ProductFormula) (i : K →+* A)
    (w : FinPlace K) {t : ℝ} (ht : 0 < t) : Nonempty (H.Sample i t w) :=
  ColdPrice.ProductFormulaAt.sample_nonempty (hH i) ht w

/-- For each rational prime a scale-one functional exists for a place
extending the usual p-adic absolute value. The same homogeneous price
dominates them all on every integral tensor. -/
theorem padic_model (A : Type) [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] :
    ∃ H : ColdPrice A, H.ProductFormula ∧ ∀ p : ℕ, p.Prime →
      ∃ (v : AbsoluteValue A ℝ) (P : Functional circleWidth v),
        IsNonarchimedean v ∧ (∀ x : ℚ, v x = (padicNorm p x : ℝ)) ∧
        v p = (p : ℝ)⁻¹ ∧ 0 < v p ∧ v p < 1 ∧
        ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
          (∀ x, IsIntegral ℤ (T x)) → P.val L T ≤ H.val L T := by
  obtain ⟨H,hH⟩ := ColdPrice.exists_pf A
  refine ⟨H,hH,?_⟩
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  let w := Classical.arbitrary (PPlace ℚ p)
  obtain ⟨s⟩ := sample_at hH (Rat.castHom A) w.val zero_lt_one
  have eq (x : ℚ) : s.av x = (padicNorm p x : ℝ) := by
    calc
      _ = w.val.abv x ^ (1 : ℝ) := s.av_map x
      _ = w.val.abv x := Real.rpow_one _
      _ = ‖(x : ℚ_[p])‖ := by simpa using w.abv_ratCast x
      _ = _ := Padic.eq_padicNorm _
  have ep : s.av p = (p : ℝ)⁻¹ := by
    simpa only [Rat.cast_natCast, padicNorm.padicNorm_p hp.one_lt,
      Rat.cast_inv] using eq (p : ℚ)
  refine ⟨s.av,fromLibrary s.price,s.price.ultra,eq,ep,?_,?_,?_⟩
  · exact s.av.pos (by exact_mod_cast hp.ne_zero)
  · rw [ep]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  · intro X _ L T hT
    exact s.upper L (fun x => abv_le_one_of_isIntegral s.price.ultra (hT x))

/-- Actual local functionals in the project's interface on the algebraic
closure, with one common geometric reference. This says nothing about the
expectation of the loss under a common family of probability laws. -/
theorem padic_over_closure :
    ∃ H : Functional circleWidth (trivAV (AlgebraicClosure ℚ)),
      (∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → AlgebraicClosure ℚ)
        {a : ℝ}, 0 < a → H.val (L.map (a • ·)) T = scaleBot a (H.val L T)) ∧
      ∀ p : ℕ, p.Prime →
        ∃ (v : AbsoluteValue (AlgebraicClosure ℚ) ℝ) (P : Functional circleWidth v),
          IsNonarchimedean v ∧ (∀ x : ℚ, v x = (padicNorm p x : ℝ)) ∧
          v p = (p : ℝ)⁻¹ ∧ 0 < v p ∧ v p < 1 ∧
          ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → AlgebraicClosure ℚ),
            (∀ x, IsIntegral ℤ (T x)) → P.val L T ≤ H.val L T := by
  obtain ⟨H,_,h⟩ := padic_model (AlgebraicClosure ℚ)
  exact ⟨fromLibrary H.toPrice, fun {_} _ L T {_} ha => H.hom L T ha, h⟩

#print axioms sample_at
#print axioms padic_model
#print axioms padic_over_closure

end
end Erdos366.Prices.Laws
