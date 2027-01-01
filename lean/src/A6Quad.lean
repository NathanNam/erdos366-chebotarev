import A6Data
import A6Log

noncomputable section
open Finset Matrix
namespace Erdos366.A6.Bands

variable {ι : Type} [LinearOrder ι]

/-- Same signs contribute through G. Opposite signs contribute through K.
The identity is pointwise, so it does not require symmetry of P. -/
private lemma split_entry (s : Bands ι) (i j : ι) (w : ℝ) (z : ℂ) :
    star (s.x z i) *
      ((if (s.b i < 0 ↔ s.b j < 0) then w else 0 : ℝ) : ℂ) * s.x z j -
    (((s.x z i * ((if (s.b i < 0 ↔ s.b j < 0) then 0 else -w : ℝ) : ℂ) *
      s.x z j).re : ℝ) : ℂ) = (w : ℂ) * (‖z‖ : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, Complex.sq_norm]
  by_cases hi : s.b i < 0 <;> by_cases hj : s.b j < 0 <;>
    apply Complex.ext <;> simp [x, hi, hj, Complex.normSq_apply] <;> ring

variable [Fintype ι]

/-- The signed blocks give exactly the prescribed quadratic form. -/
theorem split_quad (s : Bands ι) (P : Matrix ι ι ℝ) (h : P *ᵥ (fun _ => 1) = s.m) :
    s.quad (Matrix.of fun i j => if (s.b i < 0 ↔ s.b j < 0) then P i j else 0)
      (Matrix.of fun i j => if (s.b i < 0 ↔ s.b j < 0) then 0 else -P i j) := by
  have rows (i : ι) : (∑ j, P i j) = s.m i := by
    simpa only [mulVec, dotProduct, mul_one] using congrFun h i
  intro z
  simp only [of_apply, Complex.re_sum, Complex.ofReal_sum, ← sum_sub_distrib, s.split_entry]
  simp only [← sum_mul, ← Complex.ofReal_sum, rows, r]

/-- Substituting both diagonal formulas into the definition of cost gives P₀. -/
theorem split_cost (s : Bands ι) (L U : Matrix ι ι ℝ)
    (hf : ∀ i, 0 < s.F i) (hg : ∀ i, 0 < s.Frev i)
    (hl : ∀ i, L i i = if s.b i < 0 then Real.sqrt (s.Frev i) else Real.sqrt (s.F i))
    (hu : ∀ i, U i i = (if s.b i < 0 then Real.sqrt (s.F i) else Real.sqrt (s.Frev i))⁻¹) :
    s.cost L U = s.P0 := by
  calc
    _ = (∑ i, (s.b i * Real.log (s.F i) - s.a i * Real.log (s.Frev i))) / 2 := by
      rw [cost, sum_div]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : s.b i < 0 <;>
        simp only [p, q, hl i, hu i, hi, ite_true, ite_false, Real.log_inv,
          Real.log_sqrt (hf i).le, Real.log_sqrt (hg i).le] <;> ring
    _ = _ := by rw [s.log_formula]; ring

#print axioms split_entry
#print axioms split_quad
#print axioms split_cost

end Erdos366.A6.Bands
