import S14Quot
import S14Bezout

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Jets NumberField
open scoped TensorProduct
variable {p : Nat.Primes} {F : Fontaine p} {E : Type} [Field E] [NumberField E]
variable {s t : ℤ} {d : ℕ}

variable [IsGalois ℚ E] (g h : Fontaine.Branch p E)

variable {r : ℝ}

theorem upper_mod (hr : 0 ≤ r) (hr' : r < 1) (hp : ‖(p.val:ℂ_[p])‖ ≤ r)
    (ht : t = s+d) (hc : ∀ b : 𝓞 E, ‖(g b)^(p.val^d) - h b‖ ≤ r) :
    ‖(actual t h).e (actual s g).ξ‖ ≤ r := by
  let R := OC p ⧸ smallIdeal p hr
  have : CharP R p.val := small_char hr hr' hp
  have H : (iterateFrobenius R p.val d).comp (reduced hr s g) = reduced hr t h :=
    (prism p).pair_ext (coeff_mod g h hr hp hr' ht) (fun b => const_mod g h hr s t b (hc b))
  let z := (actual s g).ξ
  have hz : integralEval s g z = 0 := Subtype.ext (at_zero (actual s g))
  have he : reduced hr t h z = 0 := by
    rw [← H,RingHom.comp_apply,reduced,RingHom.comp_apply,hz,map_zero,map_zero]
  exact (Ideal.Quotient.eq_zero_iff_mem.mp he : integralEval t h z ∈ smallIdeal p hr)

theorem upper_equal (s : ℤ) (hr : 0 ≤ r) (hc : ∀ b : 𝓞 E, ‖g b - h b‖ ≤ r) :
    ‖(actual s h).e (actual s g).ξ‖ ≤ r := by
  have H : reduced hr s g = reduced hr s h := by
    apply (prism p).pair_ext
    · intro x
      apply congrArg (Ideal.Quotient.mk (smallIdeal p hr))
      apply Subtype.ext
      change slotEv (prism p) s g (algebraMap _ _ x) =
        slotEv (prism p) s h (algebraMap _ _ x)
      rw [slotEv_incl,slotEv_incl]
    · intro b
      rw [reduced,reduced,RingHom.comp_apply,RingHom.comp_apply,cut_eq,
        eval_constant,eval_constant]
      exact hc b
  let z := (actual s g).ξ
  have hz : integralEval s g z = 0 := Subtype.ext (at_zero (actual s g))
  have he : reduced hr s h z = 0 := by
    rw [← H,reduced,RingHom.comp_apply,hz,map_zero]
  exact (Ideal.Quotient.eq_zero_iff_mem.mp he : integralEval s h z ∈ smallIdeal p hr)

end
end Erdos366.Sep
