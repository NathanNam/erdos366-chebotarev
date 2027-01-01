import A57Coeff

namespace Erdos366.Affine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix MvPolynomial Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Hermite Erdos366.Phase Erdos366.Score

variable {ι n K E : Type} [Field K] [Field E]
variable (a : AbsoluteValue K ℝ) (ha : IsNonarchimedean a)

def integralRing (ha : IsNonarchimedean a) : Subring K where
  carrier := {x | a x ≤ 1}
  one_mem' := (map_one a).le
  zero_mem' := (map_zero a).le.trans zero_le_one
  add_mem' {x y} hx hy := (ha x y).trans (max_le hx hy)
  mul_mem' {x y} hx hy := by
    show a (x*y) ≤ 1
    rw [map_mul]
    exact (mul_le_of_le_one_left (a.nonneg y) hx).trans hy
  neg_mem' {x} hx := (map_neg_eq_map a x).le.trans hx

def weights (w : ι → ℝ) (h : ℝ) (b : ℕ) : Option ι → ℝ :=
  Option.elim' (-h / b) (fun j => w j / b)

variable (f : E →+* K) (z : ι → K) (D : K) (e : n → ι) (l : n → ℝ)

/-- The same unscaled inequalities handle every positive degree b. -/
theorem basis_of_values {w : ι → ℝ} {h : ℝ} (hh : 0 ≤ h) {b : ℕ} (hb : 0 < b)
    (hc : ∀ x, a (f x) ≤ 1)
    (hz : ∀ j, a (z j) = Real.exp (-(w j / b))) (hd : a D = Real.exp (h / b))
    (hw : ∀ j, h ≤ w j) (hg : ∀ i k, l k < l i → h ≤ w (e i) - w (e k)) :
    Basis (integralRing a ha) f z D e l := by
  have hp : 0 < (b : ℝ) := by exact_mod_cast hb
  have bound (x : K) (r : ℝ) (hr : h ≤ r) (hx : a x = Real.exp (-(r / b))) :
      x ∈ integralRing a ha ∧ D*x ∈ integralRing a ha := by
    change a x ≤ 1 ∧ a (D*x) ≤ 1
    rw [map_mul,hd,hx,← Real.exp_add,Real.exp_le_one_iff,Real.exp_le_one_iff]
    exact ⟨neg_nonpos.mpr (div_nonneg (hh.trans hr) hp.le),
      by rw [← sub_eq_add_neg]; exact sub_nonpos.mpr (div_le_div_of_nonneg_right hr hp.le)⟩
  have hrt (i k : n) (hki : l k < l i) :=
    bound (z (e i)/z (e k)) _ (hg i k hki) (by
      rw [map_div₀,hz,hz,← Real.exp_sub,sub_div,neg_sub,neg_sub_neg])
  refine ⟨hc,?_,fun j => (bound _ _ (hw j) (hz j)).1,fun j =>
    (bound _ _ (hw j) (hz j)).2,fun i k hh' => (hrt i k hh').1,
    fun i k hh' => (hrt i k hh').2⟩
  intro j hj
  exact (Real.exp_pos _).ne' ((hz j).symm.trans (by rw [hj,map_zero]))

end
end Erdos366.Affine
