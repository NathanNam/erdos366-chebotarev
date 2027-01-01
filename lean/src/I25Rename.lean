import I25Coeff

namespace Erdos366.Prices.Interp

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A ν μ X : Type} [Field A] [Finite X] {v : AbsoluteValue A ℝ}

theorem wt_rename (d : ν →₀ ℕ) (f : ν ↪ μ) (w : μ → ℝ) :
    wt (Finsupp.mapDomain f d) w = wt d (w ∘ f) :=
  Finsupp.sum_mapDomain_index_inj (s := d) (h := fun j n => (n : ℝ) * w j) f.injective

/-- The scalar Gauss formula is invariant under relabeling, including
the inclusion of a finite set of indeterminates into an infinite set. -/
theorem radius_rename (v : AbsoluteValue A ℝ) (P : MvPolynomial ν A) (hP : P ≠ 0)
    (f : ν ↪ μ) (w : μ → ℝ) (hr : MvPolynomial.rename f P ≠ 0) :
    (MvPolynomial.rename f P).support.sup' (MvPolynomial.support_nonempty.mpr hr)
        (fun d => v ((MvPolynomial.rename f P).coeff d) * Real.exp (-(wt d w))) =
      P.support.sup' (MvPolynomial.support_nonempty.mpr hP)
        (fun d => v (P.coeff d) * Real.exp (-(wt d (w ∘ f)))) := by
  simp only [MvPolynomial.support_rename_of_injective f.injective, Finset.sup'_image]
  refine Finset.sup'_congr _ rfl (fun d _ => ?_)
  rw [Function.comp_apply, MvPolynomial.coeff_rename_mapDomain _ f.injective, wt_rename]

theorem active_rename (P : X → MvPolynomial ν A) (f : ν ↪ μ) :
    active (MvPolynomial.rename f ∘ P) = (active P).image (Finsupp.mapDomain f) := by
  simp only [active, Function.comp_apply, MvPolynomial.support_rename_of_injective f.injective,
    Finset.biUnion_image]

omit [Finite X] in
theorem rename_power (P : X → MvPolynomial ν A) (f : ν ↪ μ) (n : ℕ) :
    tpow (MvPolynomial.rename f ∘ P) n = MvPolynomial.rename f ∘ tpow P n := by
  funext x
  simp [tpow, tpi]

/-- In each tensor power, exactly the relabeled exponents occur.
The approximation therefore agrees before taking any limit. -/
theorem approx_rename (Q : PlanePrice v) (L : Layout Plane X)
    (P : X → MvPolynomial ν A) (hP : P ≠ 0) (f : ν ↪ μ) (w : μ → ℝ) (n : ℕ)
    (hr : MvPolynomial.rename f ∘ P ≠ 0) :
    approx Q L (MvPolynomial.rename f ∘ P) hr w n = approx Q L P hP (w ∘ f) n := by
  unfold approx peak
  apply congrArg (· / (n : ℝ))
  simp only [rename_power, active_rename, Finset.sup'_image]
  refine Finset.sup'_congr _ rfl (fun d _ => ?_)
  have hc : coeff (MvPolynomial.rename f ∘ tpow P n) (Finsupp.mapDomain f d) =
      coeff (tpow P n) d := by
    funext x
    exact MvPolynomial.coeff_rename_mapDomain _ f.injective _ _
  rw [Function.comp_apply, hc, wt_rename]

end
end Erdos366.Prices.Interp
