import OrientAverage
import OrientPair

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
  {M N : ℕ}

variable (T : Slots K M) (v : PPlace K p.val)

theorem centered_row (i : Fin N) (g : Aut K) (y : Aut K → ℝ) (hy : Sided T y) :
    (∑ h, fullKernel v i i g h * (y h - y g)) =
      if p.val = M then degreeMean y - y g else 0 := by
  split
  · next hp => subst M; exact special_centered v T i g y hy
  · next hp =>
    refine sum_eq_zero fun h _ => ?_
    by_cases he : fullKernel v i i g h = 0
    · rw [he,zero_mul]
    have hc := kernel_rule T v hp (le_refl i) (Or.inl he)
    rw [Nat.sub_self,pow_zero,one_mul] at hc
    rw [hy h g (hc.eq_of_lt_of_lt (T.lt _) (T.lt _)),sub_self,mul_zero]

theorem all_diagonal_row (i : Fin N) (g : Aut K) (y : Aut K → ℝ) (hy : Sided T y) :
    (∑ h, fullKernel v i i g h * y h) =
      discShare K p * y g + (if p.val = M then degreeMean y - y g else 0) := by
  have hh := centered_row T v i g y hy
  simp only [mul_sub,sum_sub_distrib,← sum_mul,diagonal_mass] at hh
  exact (sub_eq_iff_eq_add'.mp hh)

def diagForm (M : ℕ) (p : Nat.Primes) (i : Fin N) (x y : Aut K → ℝ) :=
  1/(p.val:ℝ)^i.val * (discShare K p * (∑ g, x g * y g) -
    (if p.val = M then (∑ g, x g * y g) - (∑ g, x g) * (∑ g, y g) /
      (Fintype.card (Aut K) : ℝ) else 0))

theorem diag_sided (i : Fin N) (x y : Aut K → ℝ) (hy : Sided T y) :
    rect v i i x y = diagForm M p i x y := by
  have he (g : Aut K) : (∑ h, edge v i i g h * y h * x g) =
      (1/(p.val:ℝ)^i.val) * ((discShare K p * y g +
        (if p.val = M then degreeMean y - y g else 0)) * x g) := by
    rw [← all_diagonal_row T v i g y hy]
    simp only [edge,sum_mul,mul_sum,mul_assoc]
  simp only [rect,he,diagForm,← mul_sum]
  by_cases hp : p.val = M
  · simp only [hp,↓reduceIte,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,mul_assoc,
      ← mul_sum,degreeMean,mul_comm (y _) (x _)]
    ring
  · simp only [hp,↓reduceIte,add_zero,sub_zero,mul_assoc,← mul_sum,mul_comm (y _) (x _)]

theorem rect_diag (i : Fin N) (x y : Aut K → ℝ) (hs : Sided T x ∨ Sided T y) :
    rect v i i x y = diagForm M p i x y := by
  rcases hs with hx|hy
  · rw [rect_sym,diag_sided T v i y x hx]
    simp only [diagForm,mul_comm (y _) (x _),mul_comm (∑ g, y g) (∑ g, x g)]
  · exact diag_sided T v i x y hy

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms centered_row
#print axioms all_diagonal_row
#print axioms diag_sided
#print axioms rect_diag
