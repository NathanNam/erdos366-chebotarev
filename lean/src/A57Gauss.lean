import D57Source
import I25End
namespace Erdos366.Affine
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {A J : Type} [Field A] {v : AbsoluteValue A ℝ} {F : Family J A}

/-- On constant polynomials the extended absolute value equals the base one. -/
theorem gauss_C_eq {Q : PlanePrice v} (h : IsGauss Q F) (w : J → ℝ) (a : A) :
    F.av w (insertPoly (MvPolynomial.C a)) = v a := by
  classical
  by_cases ha : a = 0
  · rw [ha,map_zero,map_zero,map_zero,map_zero]
  rw [h.1,gauss,dite_eq_right (MvPolynomial.C_ne_zero.mpr ha)]
  apply Finset.sup'_eq_of_forall
  intro m hm
  have hm' := MvPolynomial.mem_support_iff.mp hm
  have h0 : 0 = m := by
    by_contra hn
    exact hm' (by rw [MvPolynomial.coeff_C,ite_eq_right hn])
  subst m
  simp [wt]

theorem gauss_C {Q : PlanePrice (trivAV A)} (h : IsGauss Q F) (w : J → ℝ) (a : A) :
    F.av w (insertPoly (MvPolynomial.C a)) ≤ 1 := by
  rw [gauss_C_eq h]
  exact trivAV_le_one a

/-- The sign convention agrees with Interp.variable_abs in FullValues25. -/
theorem gauss_X {Q : PlanePrice v} (h : IsGauss Q F) (w : J → ℝ) (j : J) :
    F.av w (insertPoly (MvPolynomial.X j)) = Real.exp (-w j) := by
  rw [h.1,gauss,dite_eq_right (MvPolynomial.X_ne_zero _)]
  apply Finset.sup'_eq_of_forall
  intro m hm
  rw [MvPolynomial.support_X,Finset.mem_singleton] at hm
  rw [hm,MvPolynomial.coeff_X_same,map_one,one_mul]
  simp [wt]

theorem gauss_ultra (F : Family J A) (w : J → ℝ) : IsNonarchimedean (F.av w) :=
  (F.price w).ultra

/-- One and the same geometric family for every choice of weights. -/
theorem gauss_exists (J : Type) :
    ∃ F : Family J (AlgebraicClosure ℚ), ∃ Q : PlanePrice (trivAV (AlgebraicClosure ℚ)),
      IsGauss Q F := by
  obtain ⟨G,_,F,_,_,_,_,_,_,h⟩ := geometric_family J
  exact ⟨F,planar G (trivAV_ultra _),h⟩

end
end Erdos366.Affine
