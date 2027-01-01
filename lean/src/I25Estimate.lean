import I25Data
import I25Coeff
import I25Scalar

namespace Erdos366.Prices.Interp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A B ν X : Type} [Field A] [Field B] [Finite ν] [Finite X]
variable {a : Arena A B} {p : PriceAt B} {v : AbsoluteValue A ℝ}

abbrev RatFunField (ν A : Type) [Field A] := FractionRing (MvPolynomial ν A)

def insertPoly : MvPolynomial ν A →+* RatFunField ν A := algebraMap _ _

variable {Q : PlanePrice v} (r : Lifted Q) (w : ν → ℝ)

/-- Restrict the price to the actual rational function field. -/
def extension (r : Lifted Q) (w : ν → ℝ) : PlanePrice (fracAV r.good w) :=
  fracPrice r.good w

theorem polynomial_value (L : Layout Plane X) (P : X → MvPolynomial ν A) :
    (extension r w).real L (insertPoly ∘ P) = r.lab.price.real L (r.arena.eval w ∘ P) :=
  frac_real r.good w L P

theorem constant_value (L : Layout Plane X) (T : X → A) :
    (extension r w).real L (insertPoly ∘ (MvPolynomial.C ∘ T)) = Q.real L T := by
  rw [polynomial_value, ← r.const]
  exact congrArg (r.lab.price.real L) (funext fun x => r.arena.eval_C w (T x))

theorem polynomial_abs (T : MvPolynomial ν A) (hT : T ≠ 0) :
    fracAV r.good w (insertPoly T) =
    T.support.sup' (MvPolynomial.support_nonempty.mpr hT)
      (fun d => v (T.coeff d) * Real.exp (-(wt d w))) := by
  unfold insertPoly
  rw [gauss_av r.good w T hT]
  simp only [r.agree]

theorem constant_abs (x : A) :
    fracAV r.good w (insertPoly (MvPolynomial.C x)) = v x := by
  unfold insertPoly
  rw [frac_av, Arena.eval_C, r.agree]

theorem bound_core {L : Layout Plane X} {s : Finset Plane} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) {P : X → MvPolynomial ν A} (hP : P ≠ 0) (n : ℕ)
    {C : Finset (ν →₀ ℕ)} (hC : ∀ x, (tpow P n x).support ⊆ C) :
    |(n : ℝ) * (extension r w).real L (insertPoly ∘ P) - peak Q L P hP w n| ≤
      Flat.width s * Real.log C.card := by
  rw [polynomial_value]
  refine abs_sub_le_iff.mpr ⟨?_,?_⟩
  · obtain ⟨d,hd,hu⟩ := upper_power r.good w hs hL hP n hC
    rw [r.const] at hu
    have h := Finset.le_sup' (fun e => Q.real (L.pow n) (coeff (tpow P n) e) - wt e w)
      (mem_active.mpr hd)
    exact sub_le_iff_le_add'.mpr (hu.trans (add_le_add_left h _))
  · refine sub_le_iff_le_add'.mpr ?_
    apply Finset.sup'_le
    intro d hd
    have h := r.good.lower w hs ((L.supp_pow n).trans hL) hC (mem_active.mp hd)
    rw [r.const, eval_pow, real_tpow _ _ (eval_ne (r.good.inj w) hP)] at h
    exact h

/-- The stated binomial error, for each n and each allowed site cover. -/
theorem estimate {L : Layout Plane X} {s : Finset Plane}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) {P : X → MvPolynomial ν A}
    (hP : P ≠ 0) {D : ℕ} (hD : ∀ x, (P x).totalDegree ≤ D) {n : ℕ} (hn : 0 < n) :
    |(extension r w).real L (insertPoly ∘ P) - approx Q L P hP w n| ≤
      circleWidth s / n * Real.log (Nat.choose (n * D + Nat.card ν) (Nat.card ν)) := by
  obtain ⟨C,hc,hC⟩ := cover_power hD n
  have h := bound_core r w hs hL hP n hC
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [hc,← circleWidth_eq_flat] at h
  rw [approx, div_mul_eq_mul_div, ← mul_div_cancel_left₀
    ((extension r w).real L (insertPoly ∘ P)) hn'.ne', ← sub_div,
    abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right h hn'.le

end
end Erdos366.Prices.Interp
