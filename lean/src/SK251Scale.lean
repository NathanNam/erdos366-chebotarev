import SK250End
import H57Estimate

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


open Erdos366.Hermite Erdos366.Change Matrix
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] (C : I → ℝ) (b : ℕ) (y : I → ℂ) (Z : Matrix I I ℂ)

def one251 (i : I) : ℂ := (Real.exp (-C i) : ℂ) * y i

def two251 : Matrix I I ℂ :=
  Matrix.of fun i j => (Real.exp (-C i) : ℂ) * Z i j * (Real.exp (-C j) : ℂ)

def argument251 (z : I → ℂ) (i : I) : ℂ :=
  ((Real.exp (C i)/Real.sqrt b : ℝ) : ℂ) * z i

omit [Fintype I] in
theorem symm251 (hs : Z.IsSymm) : (two251 C Z).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [two251,Matrix.of_apply]
  rw [hs.apply i j]
  ring

omit [Fintype I] in
theorem cancel251 (z : I → ℂ) (i : I) :
    argument251 C b z i * (Real.exp (-C i) : ℂ) = z i / (Real.sqrt b : ℂ) := by
  have he : (Real.exp (C i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [argument251,Real.exp_neg,Complex.ofReal_inv,Complex.ofReal_div]
  rw [div_eq_mul_inv,div_eq_mul_inv]
  calc
    _ = (z i * (Real.sqrt b : ℂ)⁻¹) * ((Real.exp (C i) : ℂ) * (Real.exp (C i) : ℂ)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ he,mul_one]

theorem linear251 (z : I → ℂ) :
    argument251 C b z ⬝ᵥ one251 C y = (z ⬝ᵥ y) / (Real.sqrt b : ℂ) := by
  simp only [dotProduct,one251, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,cancel251,div_mul_eq_mul_div]

theorem quadratic251 (z : I → ℂ) :
    argument251 C b z ⬝ᵥ (two251 C Z *ᵥ argument251 C b z) =
      (z ⬝ᵥ Z *ᵥ z) / (b:ℂ) := by
  have hs : (Real.sqrt b : ℂ)^2 = (b : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  simp only [dotProduct,mulVec,two251,Matrix.of_apply,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = (argument251 C b z i * (Real.exp (-C i) : ℂ)) * Z i j *
        (argument251 C b z j * (Real.exp (-C j) : ℂ)) := by ring
    _ = _ := by rw [cancel251,cancel251,← hs]; ring

theorem rescale251 (hb : 0 < b) (z : I → ℂ) :
    MvPolynomial.eval z (generator b y Z) =
      (Real.sqrt b : ℂ) * (argument251 C b z ⬝ᵥ one251 C y) -
        (argument251 C b z ⬝ᵥ (two251 C Z *ᵥ argument251 C b z)) / 2 := by
  have hr : (Real.sqrt b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hb)).ne'
  rw [linear251,quadratic251,generator_eval,mul_div_cancel₀ _ hr]
  ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.one251
#print axioms Erdos366.Skeleton.Neutral.two251
#print axioms Erdos366.Skeleton.Neutral.argument251
#print axioms Erdos366.Skeleton.Neutral.symm251
#print axioms Erdos366.Skeleton.Neutral.cancel251
#print axioms Erdos366.Skeleton.Neutral.linear251
#print axioms Erdos366.Skeleton.Neutral.quadratic251
#print axioms Erdos366.Skeleton.Neutral.rescale251
