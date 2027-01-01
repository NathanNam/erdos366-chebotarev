import B57Source

namespace Erdos366.Score
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Score obtained by eliminating the conjugated unknown. For nonsymmetric
inputs this defines an auxiliary expression used only for continuity. -/
def aux (X : Matrix n n ℂ) (W : n → ℂ) : ℝ :=
  (star ((1 - X * Xᴴ)⁻¹ *ᵥ (W - X *ᵥ star W)) ⬝ᵥ W).re

theorem defect_unit {X : Matrix n n ℂ} (hx : ‖X‖ < 1) : IsUnit (1 - X * Xᴴ) := by
  have h : ‖-Xᴴ‖ < 1 := by rw [norm_neg,← star_eq_conjTranspose,norm_star]; exact hx
  simpa only [mul_neg,← sub_eq_add_neg] using j_unit hx h

/-- Continuity on the entire open ball, without a symmetry restriction. -/
theorem aux_at {X : Matrix n n ℂ} {W : n → ℂ} (hx : ‖X‖ < 1) :
    ContinuousAt (fun p : Matrix n n ℂ × (n → ℂ) => aux p.1 p.2) (X,W) := by
  have hi : ContinuousAt (fun A : Matrix n n ℂ => A⁻¹) (1 - X * Xᴴ) :=
    (inverse_at (Xf := id) (z := 1 - X * Xᴴ) analyticAt_id (defect_unit hx)).continuousAt
  have ha : Continuous (fun p : Matrix n n ℂ × (n → ℂ) => 1 - p.1 * p.1ᴴ) :=
    continuous_const.sub (continuous_fst.mul continuous_fst.matrix_conjTranspose)
  have hb : Continuous (fun p : Matrix n n ℂ × Matrix n n ℂ × (n → ℂ) =>
      (star (p.1 *ᵥ (p.2.2 - p.2.1 *ᵥ star p.2.2)) ⬝ᵥ p.2.2).re) := by
    have hw : Continuous (fun q : Matrix n n ℂ × Matrix n n ℂ × (n → ℂ) => q.2.2) :=
      continuous_snd.snd
    have hx' : Continuous (fun q : Matrix n n ℂ × Matrix n n ℂ × (n → ℂ) => q.2.1) :=
      continuous_snd.fst
    have hA : Continuous (fun q : Matrix n n ℂ × Matrix n n ℂ × (n → ℂ) => q.1) :=
      continuous_fst
    exact Complex.continuous_re.comp ((hA.matrix_mulVec
      (hw.sub (hx'.matrix_mulVec hw.star))).star.dotProduct hw)
  have hc : ContinuousAt (fun p : Matrix n n ℂ × (n → ℂ) => (1 - p.1 * p.1ᴴ)⁻¹) (X,W) :=
    hi.comp_of_eq (ha.continuousAt (x := (X,W))) rfl
  have h := hb.continuousAt.comp (hc.prodMk continuousAt_id)
  exact h

/-- The auxiliary formula gives exactly the source score at symmetric inputs. -/
theorem aux_eq {X : Matrix n n ℂ} (hs : X.IsSymm) (hx : ‖X‖ < 1) (W : n → ℂ) :
    aux X W = Q X W := by
  obtain ⟨v,hv⟩ := (solution hx W).exists
  have he : star (X *ᵥ star v) = Xᴴ *ᵥ v := by
    rw [star_mulVec,star_star,← mulVec_transpose,hs.conjTranspose.eq]
  have hh : W - X *ᵥ star W = (1 - X * Xᴴ) *ᵥ v := by
    rw [← hv,star_add,he,mulVec_add,mulVec_mulVec,sub_mulVec,one_mulVec]
    abel
  rw [aux,hh,mulVec_mulVec,inv_left (defect_unit hx),one_mulVec,Q_eq hx hv]

end
end Erdos366.Score
