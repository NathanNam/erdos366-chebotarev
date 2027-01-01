import S14OC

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

variable {r : ℝ} (g h : Fontaine.Branch p E)

theorem eval_constant (s : ℤ) (b : 𝓞 E) :
    (integralEval s g ((prism p).const E b) : ℂ_[p]) = g b := by
  change slotEv (prism p) s g ((1 : (prism p).A) ⊗ₜ[ℤ] b) = _
  rw [slotEv_tmul,map_one,map_one,one_mul]

theorem const_mod (hr : 0 ≤ r) (s t : ℤ) (b : 𝓞 E)
    (hb : ‖(g b)^(p.val^d) - h b‖ ≤ r) :
    (reduced hr s g ((prism p).const E b))^(p.val^d) =
    reduced hr t h ((prism p).const E b) := by
  unfold reduced
  rw [RingHom.comp_apply,RingHom.comp_apply,← map_pow,cut_eq]
  change ‖(↑(integralEval s g ((prism p).const E b)) : ℂ_[p]) ^ (p.val^d) -
    (↑(integralEval t h ((prism p).const E b)) : ℂ_[p])‖ ≤ r
  rwa [eval_constant,eval_constant]

theorem coeff_mod (hr : 0 ≤ r) (hp : ‖(p.val:ℂ_[p])‖ ≤ r) (hr' : r < 1)
    (ht : t = s+d) (a : (prism p).A) :
    (reduced hr s g ((prism p).incl E a))^(p.val^d) =
    reduced hr t h ((prism p).incl E a) := by
  let R := OC p ⧸ smallIdeal p hr
  have hc : CharP R p.val := small_char hr hr' hp
  let f := (reduced hr s g).comp ((prism p).incl E)
  let k := (reduced hr t h).comp ((prism p).incl E)
  have hfg : (iterateFrobenius R p.val d).comp f = k := by
    apply Erdos366.Rho.digit_ext p 1 (by rw [pow_one]; exact CharP.cast_eq_zero R p.val)
    intro z
    rw [RingHom.comp_apply,iterateFrobenius_def]
    unfold f k reduced
    simp only [RingHom.comp_apply,← map_pow]
    apply congrArg (Ideal.Quotient.mk (smallIdeal p hr))
    apply Subtype.ext
    change slotEv (prism p) s g ((prism p).incl E (L62.bracket p z ^ (p.val^d))) =
      slotEv (prism p) t h ((prism p).incl E (L62.bracket p z))
    rw [map_pow,map_pow]
    unfold Fontaine.incl
    rw [slotEv_incl,slotEv_incl]
    exact (evaluation_power (bracket_mem p z) ht).symm
  exact DFunLike.congr_fun hfg a

end
end Erdos366.Sep
