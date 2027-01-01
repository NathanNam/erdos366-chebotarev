import Q58Fixed
import SK147Portal

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Matrix
open scoped Matrix.Norms.L2Operator

/-- The off-diagonal block is a scalar times a unitary interchange. -/
theorem pairNorm241 (ξ : ℂ) : ‖!![(0 : ℂ),ξ;ξ,0]‖ = ‖ξ‖ := by
  let T := !![(0 : ℂ),1;1,0]
  have ht : star T * T = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, Matrix.mul_apply, Fin.sum_univ_two]
  have hn := CStarRing.norm_star_mul_self (x := T)
  rw [ht, norm_one] at hn
  have hone : ‖T‖ = 1 := by nlinarith [norm_nonneg T]
  have hm : !![(0 : ℂ),ξ;ξ,0] = ξ • T := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T]
  rw [hm,norm_smul,hone,mul_one]

/-- Evaluate the two-variable form using the explicit solution of the
antilinear system. The conjugate goes on the matrix coefficient. -/
theorem pairQ241 (ξ U V : ℂ) (hξ : ‖ξ‖ < 1) :
    Erdos366.Change.Q !![0,ξ;ξ,0] ![U,V] =
      (‖U‖^2 + ‖V‖^2 - 2 * (star ξ * U * V).re)/(1 - ‖ξ‖^2) := by
  let r : ℝ := 1 - ‖ξ‖^2
  have hr : 0 < r := sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hξ)
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hc : star (r : ℂ) = (r : ℂ) := by simp
  let f (u v : ℂ) := (u - ξ * star v) / (r : ℂ)
  have hs (u v : ℂ) : f u v + ξ * star (f v u) = u := by
    unfold f
    rw [star_div₀, hc, star_sub, star_mul, star_star, ← mul_div_assoc, ← add_div,
      div_eq_iff hn]
    dsimp [r]
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
      ← Complex.mul_conj', ← Complex.star_def]
    ring
  have hsol : ![f U V, f V U] + !![0,ξ;ξ,0] *ᵥ star ![f U V, f V U] = ![U,V] := by
    funext i
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]
    · exact hs U V
    · exact hs V U
  have he : star ![f U V, f V U] ⬝ᵥ ![U,V] =
      (((‖U‖^2 + ‖V‖^2 : ℝ) : ℂ) - 2 * (star ξ * U * V)) / (r : ℂ) := by
    rw [Matrix.vec2_dotProduct]
    change star (f U V) * U + star (f V U) * V = _
    unfold f
    simp only [star_div₀,hc,star_sub,star_mul,star_star,div_mul_eq_mul_div,← add_div]
    rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow,
      ← Complex.conj_mul', ← Complex.conj_mul', ← Complex.star_def]
    ring
  rw [Erdos366.Change.Q_eq ((pairNorm241 ξ).trans_lt hξ) hsol, he,
    Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re, two_mul, Complex.add_re, ← two_mul]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pairNorm241
#print axioms Erdos366.Skeleton.Neutral.pairQ241
