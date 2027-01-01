import OAI.NumberTheory.Beal.Gauss.Lift
import OAI.NumberTheory.Beal.Gauss.Power
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum

/-! Prices 2.5, lines 1157–1162. The expansion follows the argument in
OAI/NumberTheory/Beal/Gauss/Coefficients.lean, keeping both the power
and the prescribed set of sites fixed. -/
namespace Erdos366.Prices.Interp
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A B ν X : Type} [Field A] [Field B]

theorem eval_pow {P : X → MvPolynomial ν A} (f : MvPolynomial ν A →+* B) (n : ℕ) :
    f ∘ tpow P n = tpow (f ∘ P) n := by
  funext x
  simp [tpow, tpi]

variable [Finite ν] [Finite X]

/-- At any prescribed power, a nonzero coefficient of that power
controls the evaluated tensor. The cost uses just the chosen cover. -/
theorem upper_power {a : Arena A B} {p : PriceAt B} (hg : Good a p)
    (w : ν → ℝ) {L : Layout Plane X} {s : Finset Plane}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) {P : X → MvPolynomial ν A}
    (hP : P ≠ 0) (n : ℕ) {D : Finset (ν →₀ ℕ)}
    (hD : ∀ x, (tpow P n x).support ⊆ D) :
    ∃ d, coeff (tpow P n) d ≠ 0 ∧
      (n : ℝ) * p.price.real L (a.eval w ∘ P) ≤
        p.price.real (L.pow n) (a.emb ∘ coeff (tpow P n) d) -
          wt d w + Flat.width s * Real.log D.card := by
  classical
  have he : a.eval w ∘ P ≠ 0 := eval_ne (hg.inj w) hP
  have hx : tpow (a.eval w ∘ P) n =
      ∑ d : D, mon d.val (a.x w) • (a.emb ∘ coeff (tpow P n) d.val) := by
    rw [← eval_pow]
    funext x
    rw [Finset.sum_apply]
    exact expand (hD x) _ _
  have hn := tpow_ne_zero he n
  rw [hx] at hn
  obtain ⟨d,hne,h⟩ := p.price.exists_term_real hs ((L.supp_pow n).trans hL) hn
  have hd : a.emb ∘ coeff (tpow P n) d.val ≠ 0 := fun h => hne (by rw [h, smul_zero])
  have hz : mon d.val (a.x w) ≠ 0 := fun h => hne (by rw [h, zero_smul])
  rw [← hx, real_tpow _ _ he, real_smul _ _ hz hd, Fintype.card_coe,
    mon_radius (f := p.av) (w := -w) (hg.generic.av_x w), Real.log_exp, map_neg] at h
  refine ⟨d.val, fun hh => hd (by rw [hh]; funext; exact map_zero _), ?_⟩
  rwa [sub_eq_neg_add]

end
end Erdos366.Prices.Interp
