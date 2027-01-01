import S14Lift
import R68CoeffBase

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

variable {r : ℝ}

def smallIdeal (p : Nat.Primes) {r : ℝ} (hr : 0 ≤ r) : Ideal (OC p) where
  carrier := {x | ‖(x : ℂ_[p])‖ ≤ r}
  zero_mem' := show ‖((0 : OC p) : ℂ_[p])‖ ≤ r by simpa using hr
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max (x : ℂ_[p]) (y : ℂ_[p])).trans
    (max_le hx hy)
  smul_mem' x y hy := by
    change ‖(x : ℂ_[p]) * (y : ℂ_[p])‖ ≤ r
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (show ‖(x : ℂ_[p])‖ ≤ 1 from x.property)).trans hy

def integralEval (s : ℤ) (g : Fontaine.Branch p E) : (prism p).R E →+* OC p :=
  (slotEv (prism p) s g).codRestrict (OC p) (fun z => slotEv_norm _ _ _ z)

theorem small_char (hr : 0 ≤ r) (h : r < 1) (hp : ‖(p.val:ℂ_[p])‖ ≤ r) :
    CharP (OC p ⧸ smallIdeal p hr) p.val := by
  have : Nontrivial (OC p ⧸ smallIdeal p hr) := Ideal.Quotient.nontrivial_iff.mpr
    ((Ideal.ne_top_iff_one _).mpr (fun h1 => h.not_ge (by
      change ‖(1:ℂ_[p])‖ ≤ r at h1
      rwa [norm_one] at h1)))
  apply (CharP.charP_iff_prime_eq_zero p.prop).mpr
  rw [← map_natCast (Ideal.Quotient.mk (smallIdeal p hr)),Ideal.Quotient.eq_zero_iff_mem]
  change ‖((p.val : OC p) : ℂ_[p])‖ ≤ r
  simpa using hp

def reduced (hr : 0 ≤ r) (s : ℤ) (g : Fontaine.Branch p E) :=
  (Ideal.Quotient.mk (smallIdeal p hr)).comp (integralEval s g)

theorem cut_eq (hr : 0 ≤ r) {x y : OC p} :
    Ideal.Quotient.mk (smallIdeal p hr) x = Ideal.Quotient.mk (smallIdeal p hr) y ↔
    ‖(x:ℂ_[p]) - (y:ℂ_[p])‖ ≤ r := Ideal.Quotient.eq

end
end Erdos366.Sep
