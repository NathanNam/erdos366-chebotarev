import DilFubini
import DilParts
import DilPulsePrim

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {p : ℝ → ℂ} {C : ℝ} {z : ℂ}

def primWeight (p : ℝ → ℂ) (z : ℂ) (t : ℝ) := (t:ℂ)^(z-2-1) • prim p t

theorem prim_weight {t : ℝ} (ht : 0 < t) :
    primWeight p z t = (t:ℂ)^z * prim p t / (t:ℂ)^3 ∧
    primWeight p z t = (t:ℂ)^(z-1) * prim p t / (t:ℂ)^2 := by
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h2 : (t:ℂ)^(2:ℂ) = (t:ℂ)^2 := by norm_cast
  rw [primWeight,Complex.cpow_sub _ 1 hn,Complex.cpow_one,Complex.cpow_sub z 2 hn,
    Complex.cpow_sub z 1 hn,Complex.cpow_one,h2,smul_eq_mul]
  constructor <;> field_simp

theorem prim_upper (z : ℂ) (p : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ t in Set.Ioi x, primWeight p z t / (t:ℂ)^z) =
      ∫ t in Set.Ioi x, prim p t/(t:ℂ)^3 := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp := hx.trans ht
  have hn : (t:ℂ)^z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hp.ne'))
  dsimp only
  rw [(prim_weight hp).1]
  field_simp

theorem cell_mellin (hp : GoodShift p C) (hb : ∀ v : ℝ, 0 < v → ‖p v‖ ≤ 1)
    (hl : 1 < z.re) (hu : z.re < 2) :
    HasMellin (cellTail p) z (reflected p z / z) := by
  have hz := zero_lt_one.trans hl
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hi : IntegrableOn (primWeight p z) (Set.Ioi 0) := prim_conv hp hl hu
  let V := fun x => ∫ t in Set.Ioi x, primWeight p z t / (t:ℂ)^z
  have hm : HasMellin V z (mellin (prim p) (z-2)/z) := upper_mellin hi hz
  have he : (fun x : ℝ => (x:ℂ)^(z-1) • cellTail p x) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x : ℝ => (2:ℂ)*((x:ℂ)^(z-1) • V x) - primWeight p z x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [cell_tail_formula hp hb hx,V,prim_upper z p hx,(prim_weight hx).2,smul_eq_mul]
    ring
  have hi' := (hm.1.integrable.const_mul (2:ℂ)).sub hi.integrable
  refine ⟨hi'.congr he.symm,?_⟩
  rw [mellin,integral_congr_ae he,integral_sub (hm.1.integrable.const_mul (2:ℂ)) hi,
    integral_const_mul]
  change 2 * mellin V z - mellin (prim p) (z-2) = _
  rw [hm.2,reflected]
  field_simp

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms primWeight
#print axioms prim_weight
#print axioms prim_upper
#print axioms cell_mellin
