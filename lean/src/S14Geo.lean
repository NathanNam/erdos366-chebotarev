import S14OC
import S14Denom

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

theorem shrink (hr : 0 ≤ r) (hr' : r < 1) (hp : ‖(p.val:ℂ_[p])‖ ≤ r)
    (x y : OC p) (hx : ‖(x:ℂ_[p]) - (y:ℂ_[p])‖ ≤ r) {q : ℕ} (hq : p.val ∣ q) :
    ‖(x:ℂ_[p])^q - (y:ℂ_[p])^q‖ ≤ r * ‖(x:ℂ_[p]) - (y:ℂ_[p])‖ := by
  let J := smallIdeal p hr
  let π := Ideal.Quotient.mk J
  let a := ∑ i ∈ Finset.range q, x^i*y^(q-1-i)
  have : CharP (OC p ⧸ J) p.val := small_char hr hr' hp
  have he : π x = π y := (cut_eq hr).mpr hx
  have hz : π a = 0 := by
    have hq0 := (CharP.cast_eq_zero_iff (OC p ⧸ J) p.val q).mpr hq
    unfold a
    simp only [map_sum,map_pow,map_mul,he,geom_sum₂_self,hq0,zero_mul]
  have ha : ‖(a:ℂ_[p])‖ ≤ r := (Ideal.Quotient.eq_zero_iff_mem.mp hz : a ∈ J)
  have h : (a:ℂ_[p]) * ((x:ℂ_[p]) - (y:ℂ_[p])) = (x:ℂ_[p])^q - (y:ℂ_[p])^q := by
    have eq := congrArg (OC p).subtype (geom_sum₂_mul x y q)
    rw [map_mul,map_sub,map_sub,map_pow,map_pow] at eq
    exact eq
  rw [← h,norm_mul]
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

theorem shrink_residue (g h : Fontaine.Branch p E) (x : 𝓞 E)
    (hx : ‖g x - h x‖ ≤ radius g) :
    let q := p.val ^ (PPlace.ofHom p g).val.f
    ‖(g x)^q - (h x)^q‖ ≤ radius g * ‖g x - h x‖ :=
  shrink (radius_pos g).le (radius_lt_one g) (prime_le_radius g)
    ⟨_,Fontaine.branch_norm g x⟩ ⟨_,Fontaine.branch_norm h x⟩ hx
    (dvd_pow_self _ (PPlace.ofHom p g).val.f_pos.ne')

end
end Erdos366.Sep
