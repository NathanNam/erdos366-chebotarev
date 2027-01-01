import OrthoMark

/-! One real parameter removes the Gram defect of a cover mark.
Every parameter preserves the determinant exactly. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open scoped ComplexConjugate
open Global366.Mark24

def factor {F : Type} [Field F] (z u : F) := (z-z^2)/(3*u)
def firstC {F : Type} [Field F] (z u t : F) := (1+2*z)/3 + factor z u*t*(1-u)
def secondC {F : Type} [Field F] (z u t : F) := (1-z)/3 + factor z u*t*(z-z^2*u)

theorem fixed_det {F : Type} [Field F] [CharZero F] {z : F} (hz : z^2+z+1=0) (u t : F) :
    (1-u)*secondC z u t - (z-z^2*u)*firstC z u t = 1 := by
  unfold firstC secondC
  linear_combination ((-2+u*(2*z-1))/3)*hz

def repaired (ζ u t : ℂ) :=
  gramPair (firstC ζ u t) (secondC ζ u t) (1-u) (ζ-ζ^2*u)

theorem gram_add (a b x y f : ℂ) :
    gramPair (a+f*x) (b+f*y) x y =
      gramPair a b x y + conj f * gramPair x y x y := by
  apply mul_left_cancel₀ (by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0) :
    (Real.sqrt 3:ℂ) ≠ 0)
  rw [mul_add,mul_left_comm _ (conj f),gramPair_expand,gramPair_expand,gramPair_expand]
  simp only [map_add,map_mul]
  ring

theorem scale_identity {ζ u : ℂ} (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) :
    conj (factor ζ u) * 3 * conj u = -(ζ-ζ^2) := by
  unfold factor
  rw [map_div₀,map_sub,root_conj hz,root_conj_sq hz,map_mul,map_ofNat]
  have hh := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hu
  field_simp
  ring

theorem repaired_exact {ζ u : ℂ} (hz : ζ^2+ζ+1=0) (t : ℂ) :
    (Real.sqrt 3:ℂ) * repaired ζ u t =
      (ζ-ζ^2)*u + (conj (factor ζ u)*conj t)*3*(1+conj u*u) := by
  have h3 : (Real.sqrt 3:ℂ)^2=3 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have ho := same_gram hz u u
  unfold markGram at ho
  unfold repaired firstC secondC
  rw [gram_add,ho,mul_add,show gramPair ((1+2*ζ)/3) ((1-ζ)/3) (1-u) (ζ-ζ^2*u) =
    overlap ζ u from rfl,overlap_exact hz,map_mul]
  linear_combination (conj (factor ζ u)*conj t)*(1+conj u*u)*h3

def ratio (r : ℝ) := r^2 / (1+r^2)

theorem repair_zero {ζ u : ℂ} (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) :
    repaired ζ u (ratio ‖u‖ : ℂ) = 0 := by
  apply mul_left_cancel₀ (by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0) :
    (Real.sqrt 3:ℂ) ≠ 0)
  have ht : (ratio ‖u‖ : ℂ)*(1+conj u*u) = conj u*u := by
    rw [Complex.conj_mul']
    unfold ratio
    norm_cast
    exact div_mul_cancel₀ _ (by positivity)
  rw [repaired_exact hz,Complex.conj_ofReal,mul_zero]
  linear_combination (conj (factor ζ u)*3)*ht + u*(scale_identity hz hu)

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms fixed_det
#print axioms repair_zero
