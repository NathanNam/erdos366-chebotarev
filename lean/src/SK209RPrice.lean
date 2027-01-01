import SK209Rotate
import OAI.NumberTheory.Beal.Gauss.Coefficients

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ

open NumberField Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators


variable {ν F B X : Type} [Field F] [Field B] {χ : ν → F}

theorem phaseIntegral209 (h : phases209 χ) (j : ν) : IsIntegral ℤ (χ j) := by
  obtain ⟨n, hn, hj⟩ := h j
  exact IsIntegral.of_pow hn (by rw [hj]; exact isIntegral_one)

/-- The coefficient check only concerns polynomials on the input side.
Expanding the actual substitution ensures each term is integral. -/
theorem spinIntegral209 (h : phases209 χ) {P : X → MvPolynomial ν F}
    (hi : ∀ x d, IsIntegral ℤ ((P x).coeff d)) (x : X) (d : ν →₀ ℕ) :
    IsIntegral ℤ (((spin209 χ ∘ P) x).coeff d) := by
  apply intPoly_coeff
  change spin209 χ (P x) ∈ intPoly ν F
  rw [spin209, Gauss.expand le_rfl]
  refine (intPoly ν F).sum_mem fun m _ => (intPoly ν F).mul_mem ?_ (intPoly_C (hi x _))
  refine (intPoly ν F).prod_mem fun j _ => (intPoly ν F).pow_mem ?_ _
  exact (intPoly ν F).mul_mem (intPoly_C (phaseIntegral209 h j)) (intPoly_X j)

theorem phaseAbs209 (h : phases209 χ) (e : F →+* B) (v : AbsoluteValue B ℝ) (j : ν) :
    v (e (χ j)) = 1 := by
  obtain ⟨n,hn,hj⟩ := h j
  apply (pow_eq_one_iff_of_nonneg (v.nonneg _) hn.ne').mp
  rw [← map_pow, ← map_pow, hj, map_one, map_one]

variable [Finite ν] [Finite X] {a : Arena F B} {p : PriceAt B}

/-- In the same arena the extracted coefficient and the lower bound of
PowerCoeff use literally the same embedded vector. Unlike the comparison
across prices in Gauss/Coefficients.lean, this requires no integrality. -/
theorem spinPriceLe209 (h : phases209 χ) (hg : Gauss.Good a p)
    (L : Layout Plane X) (w : ν → ℝ) (P : X → MvPolynomial ν F) :
    p.price.real L (a.eval w ∘ spin209 χ ∘ P) ≤ p.price.real L (a.eval w ∘ P) := by
  by_cases hP : P = 0
  · have hz : spin209 χ ∘ P = P := by
      rw [hP]
      funext x
      exact spinZero209 χ
    rw [hz]
  let z := fun j => a.emb (χ j) * a.x w j
  have hz (j : ν) : p.av (z j) = Real.exp (-w j) := by
    rw [show z j = a.emb (χ j) * a.x w j from rfl, map_mul, phaseAbs209 h a.emb p.av,
      one_mul, hg.generic.av_x]
  have he : a.eval w ∘ spin209 χ ∘ P = MvPolynomial.eval₂Hom a.emb z ∘ P :=
    funext fun x => evSpin209 χ a.emb (a.x w) (P x)
  have hn : MvPolynomial.eval₂Hom a.emb z ∘ P ≠ 0 := by
    rw [← he]
    exact Gauss.eval_ne (hg.inj w) ((spinNe209 h P).mpr hP)
  rw [he]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n,d,c,h₁⟩ := Gauss.extract_eval p a.emb z w hz L hn (half_pos hε)
  have h₂ := c.le hg w
  unfold Gauss.poly at h₂
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr c.pos)
  linarith only [h₁,h₂]

/-- Price invariance for an arbitrary polynomial vector, in particular
the auxiliary extension may have nonintegral coefficients. -/
theorem spinPrice209 (h : phases209 χ) (hg : Gauss.Good a p)
    (L : Layout Plane X) (w : ν → ℝ) (P : X → MvPolynomial ν F) :
    p.price.real L (a.eval w ∘ spin209 χ ∘ P) = p.price.real L (a.eval w ∘ P) := by
  refine le_antisymm (spinPriceLe209 h hg L w P) ?_
  simpa only [spinBack209 h P] using
    spinPriceLe209 (phasesInv209 h) hg L w (spin209 χ ∘ P)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.phaseIntegral209
#print axioms Erdos366.Skeleton.Neutral.spinIntegral209
#print axioms Erdos366.Skeleton.Neutral.phaseAbs209
#print axioms Erdos366.Skeleton.Neutral.spinPriceLe209
#print axioms Erdos366.Skeleton.Neutral.spinPrice209
