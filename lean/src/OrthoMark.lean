import MarkGram
import OrthoGrowth

/-! Exact off-diagonal Gram parameter for the fixed companion of
SpliceMarks. Every cover root gives a strictly positive parameter. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open scoped ComplexConjugate
open Global366.Mark24 Read366

def overlap (ζ u : ℂ) :=
  gramPair ((1+2*ζ)/3) ((1-ζ)/3) (1-u) (ζ-ζ^2*u)

theorem overlap_exact {ζ : ℂ} (hz : ζ^2+ζ+1=0) (u : ℂ) :
    (Real.sqrt 3:ℂ) * overlap ζ u = (ζ-ζ^2)*u := by
  unfold overlap
  rw [gramPair_expand]
  simp only [map_div₀,map_add,map_sub,map_mul,map_one,map_ofNat,root_conj hz]
  linear_combination (1-u)*hz

theorem overlap_sq {ζ : ℂ} (hz : ζ^2+ζ+1=0) (u : ℂ) :
    ‖overlap ζ u‖^2 = ‖u‖^2 := by
  have hζ : ‖ζ-ζ^2‖^2 = 3 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,← Complex.conj_mul',map_sub,root_conj hz,root_conj_sq hz]
    norm_num
    linear_combination (-ζ^2+3*ζ-3)*hz
  have hh := congrArg (fun t : ℂ => ‖t‖^2) (overlap_exact hz u)
  rw [norm_mul,norm_mul,mul_pow,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num),hζ] at hh
  linarith

theorem root_nonzero {u : ℂ} {a : ℤ} (h : evalInt u (coverPoly a) = 0) : u ≠ 0 := by
  rintro rfl
  rw [evalCover] at h
  norm_num [FullPoly] at h

theorem cover_growth {ζ u : ℂ} {a : ℤ} (hz : ζ^2+ζ+1=0)
    (h : evalInt u (coverPoly a) = 0) :
    ∃ d : ℕ, 1 ≤ d ∧ 1 < (d:ℝ)*(d+1)*‖u‖^2 ∧
      ∀ m : ℕ, ((d:ℝ)*(d+1)*‖u‖^2)^m ≤
        G (2*d*m+2) (d*m+2) (‖overlap ζ u‖^2) := by
  rw [overlap_sq hz]
  exact growth_base (pow_pos (norm_pos_iff.mpr (root_nonzero h)) _)

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms overlap_sq
#print axioms cover_growth
