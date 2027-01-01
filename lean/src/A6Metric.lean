import A6Column

noncomputable section
open Finset Matrix
namespace Erdos366.A6.Bands
variable {ι : Type} [LinearOrder ι] [Fintype ι] (s : Bands ι)

theorem gram_comm : (s.Rᵀ * s.R) * s.B = s.Bᵀ * (s.Rᵀ * s.R) := by
  have ht := congrArg Matrix.transpose s.R_B
  rw [transpose_mul, transpose_mul, diagonal_transpose] at ht
  rw [Matrix.mul_assoc, s.R_B, ← Matrix.mul_assoc s.Bᵀ, ht, Matrix.mul_assoc]

private theorem inv_facts :
    s.R⁻¹ * s.R = 1 ∧ s.R * s.R⁻¹ = 1 ∧
      s.B * s.R⁻¹ = s.R⁻¹ * diagonal s.b := by
  have hu : IsUnit s.R.det := by
    rw [Matrix.det_of_isUpperTriangular (M := s.R) (fun {i j} h => s.R_zero h), isUnit_iff_ne_zero]
    exact (prod_pos fun i _ => by rw [s.R_diag]; exact Real.sqrt_pos.mpr (s.F_pos i)).ne'
  have h₁ := s.R.nonsing_inv_mul hu
  have h₂ := s.R.mul_nonsing_inv hu
  refine ⟨h₁,h₂,?_⟩
  calc
    _ = (s.R⁻¹ * (s.R * s.B)) * s.R⁻¹ := by rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
    _ = _ := by rw [s.R_B, Matrix.mul_assoc, Matrix.mul_assoc, h₂, Matrix.mul_one]

/-- In the row eigenbasis, an invariant form killing the unit column vanishes. -/
private theorem kill (H : Matrix ι ι ℝ) (hc : H * s.B = s.Bᵀ * H)
    (hz : H *ᵥ (fun _ => 1) = 0) : H = 0 := by
  obtain ⟨hi,_,hb⟩ := s.inv_facts
  let X := (s.R⁻¹)ᵀ * H * s.R⁻¹
  have ht := congrArg Matrix.transpose hb
  rw [transpose_mul, transpose_mul, diagonal_transpose] at ht
  have hd : X * diagonal s.b = diagonal s.b * X := by
    dsimp [X]
    rw [Matrix.mul_assoc, ← hb, ← Matrix.mul_assoc, Matrix.mul_assoc _ H, hc,
      ← Matrix.mul_assoc, ht, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have hOff (i j : ι) (h : i ≠ j) : X i j = 0 := by
    have e := congrArg (fun M : Matrix ι ι ℝ => M i j) hd
    simp only [mul_diagonal,diagonal_mul] at e
    have hm : StrictMono s.b := fun _ l h => (s.sep h).trans (s.width l)
    apply (mul_eq_zero.mp (show X i j * (s.b j - s.b i) = 0 by
      rw [mul_sub, e, mul_comm (s.b i), sub_self])).resolve_right
    exact sub_ne_zero.mpr (hm.injective.ne h.symm)
  have hx : X *ᵥ (s.R *ᵥ (fun _ => 1)) = 0 := by
    dsimp [X]
    rw [mulVec_mulVec, Matrix.mul_assoc, hi, Matrix.mul_one, ← mulVec_mulVec, hz, mulVec_zero]
  have hX : X = 0 := by
    ext i j
    rw [Matrix.zero_apply]
    by_cases hij : i = j
    · subst j
      have e := congrFun hx i
      simp only [mulVec,dotProduct,mul_one,Pi.zero_apply] at e
      rw [sum_eq_single_of_mem i (mem_univ i)
        (fun k _ h => by rw [hOff i k h.symm, zero_mul])] at e
      exact (mul_eq_zero.mp e).resolve_right (s.R_sum_pos i).ne'
    · exact hOff _ _ hij
  calc
    H = s.Rᵀ * X * s.R := by
      dsimp [X]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hi,
        transpose_one, Matrix.one_mul, Matrix.mul_assoc, hi, Matrix.mul_one]
    _ = 0 := by rw [hX, Matrix.mul_zero, Matrix.zero_mul]

theorem unique_gram (Q : Matrix ι ι ℝ) (hc : Q * s.B = s.Bᵀ * Q)
    (hu : Q *ᵥ (fun _ => 1) = s.m) : s.Rᵀ * s.R = Q := by
  apply sub_eq_zero.mp
  apply s.kill
  · rw [sub_mul, mul_sub, s.gram_comm, hc]
  · rw [sub_mulVec, hu, s.gram_one, sub_self]

#print axioms gram_comm
#print axioms inv_facts
#print axioms kill
#print axioms unique_gram

end Erdos366.A6.Bands
