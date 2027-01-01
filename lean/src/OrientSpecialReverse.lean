import OrientSpecialRect
import OrientDiagonal

/-! The higher side alone suffices. Right translation at each summand changes the variable h to g*h⁻¹, fixing the evaluating high branch at 1. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} {N : ℕ} {i j : Fin N}

variable (T : Slots K p.val) (v : PPlace K p.val)

omit [IsGalois ℚ K] in
theorem sided_inverse_translate (g : Aut K) {y : Aut K → ℝ} (hy : Sided T y) :
    Sided T (fun t => y (t⁻¹*g)) := by
  intro a b hab
  apply hy
  apply T.cancel a
  have he := T.product a (b⁻¹*g)
  rw [hab] at he
  have hc := (he.trans (T.product b (b⁻¹*g)).symm).eq_of_lt_of_lt (T.lt _) (T.lt _)
  rw [mul_inv_cancel_left] at hc ⊢
  exact hc.symm

theorem special_reverse_row (hij : i < j) (g : Aut K) {y : Aut K → ℝ} (hy : Sided T y) :
    (∑ h, edge v i j g h * y h) =
      1 / (p.val:ℝ)^j.val * (∑ h, y h) / (Fintype.card (Aut K) : ℝ) := by
  let e : Aut K ≃ Aut K := (Equiv.inv (Aut K)).trans (Equiv.mulRight g)
  rw [← Equiv.sum_comp e (fun h => edge v i j g h * y h),← Equiv.sum_comp e y]
  refine Eq.trans ?_ (special_edge_row T v hij 1 (sided_inverse_translate T g hy))
  refine sum_congr rfl fun t _ => ?_
  change edge v i j g (t⁻¹*g) * y (t⁻¹*g) = _
  rw [edge_sym,edge,edge]
  have hk := kernel_move v j i (t⁻¹*g) g (t⁻¹*g)⁻¹
  rw [mul_inv_cancel,mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel,one_mul] at hk
  rw [hk]
  rfl

theorem special_rect_reverse (hij : i < j) (x : Aut K → ℝ) {y : Aut K → ℝ} (hy : Sided T y) :
    rect v i j x y =
      (1 / (p.val:ℝ)^j.val * (∑ h, y h) / (Fintype.card (Aut K) : ℝ)) * (∑ g, x g) := by
  rw [rect,mul_sum]
  exact sum_congr rfl fun g _ => by rw [← sum_mul,special_reverse_row T v hij g hy]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms sided_inverse_translate
#print axioms special_reverse_row
#print axioms special_rect_reverse
