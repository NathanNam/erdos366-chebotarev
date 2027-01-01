import PlanOne
import PlanFub
import PlanPsi

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {w : ℝ → ℝ} {D B : ℝ}

theorem exchange_kernel (hw : Integrable w) (hk : summableKernel w)
    (hd : HasRayIntegral (directMean w) D) (hb : HasRayIntegral (reflectedMean w) B)
    (κ : ℝ) :
    Integrable (fun ξ => (∫ t in Set.Ioi (0:ℝ), symbolAt κ t ξ) * w ξ) ∧
    (∫ ξ, (∫ t in Set.Ioi (0:ℝ), symbolAt κ t ξ) * w ξ) = D - κ * B := by
  let F : ℝ × ℝ → ℝ := fun z => symbolAt κ z.1 z.2 * w z.2
  have hi : Integrable F ((volume.restrict (Set.Ioi (0:ℝ))).prod volume) :=
    symbol_kernel hw hk κ
  have h₁ : (fun ξ => (∫ t in Set.Ioi (0:ℝ), symbolAt κ t ξ) * w ξ) =
      fun ξ => ∫ t in Set.Ioi (0:ℝ), F (t,ξ) := by
    funext ξ
    simp only [F,integral_mul_const]
  have h₂ : (fun t => ∫ ξ, F (t,ξ)) = fun t => directMean w t - κ * reflectedMean w t := by
    funext t
    simp only [F,symbolAt,sub_mul,mul_assoc]
    rw [integral_sub (direct_int hw t) ((reflected_int hw t).const_mul κ),integral_const_mul]
    rfl
  rw [h₁]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_prod_symm F hi,integral_prod F hi,h₂,integral_sub hd.1
    (hb.1.integrable.const_mul κ),integral_const_mul,hd.2,hb.2]

theorem symbol_integral [NeZero M] (χ : DirichletCharacter ℂ M)
    (hw : Integrable w) (hk : summableKernel w)
    (hd : HasRayIntegral (directMean w) D) (hb : HasRayIntegral (reflectedMean w) B) :
    Integrable (fun ξ => archSymbol χ.primitiveCharacter ξ * w ξ) ∧
    (∫ ξ, archSymbol χ.primitiveCharacter ξ * w ξ) =
      ((Real.log χ.conductor - (Real.eulerMascheroniConstant + Real.log (2*Real.pi))) *
      (∫ ξ, w ξ) + D - (χ (-1)).re * B)/2 := by
  obtain ⟨hi,he⟩ := exchange_kernel hw hk hd hb (χ (-1)).re
  simp only [scalar_symbol χ,div_mul_eq_mul_div,add_mul]
  refine ⟨((hw.const_mul _).add hi).div_const _, ?_⟩
  rw [integral_div,integral_add (hw.const_mul _) hi,integral_const_mul,he]
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms exchange_kernel
#print axioms symbol_integral
