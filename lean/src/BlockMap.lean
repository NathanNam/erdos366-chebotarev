import BlockFamily

/-! Read a scaled limiting matrix in the inverse block basis. The
two diagonal scalings cancel before any active submatrix is taken. -/
namespace Global366.SlotEnergy.Component.SymBlock
open Chain Matrix TwoLines
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {K : Type} [Field K] {I : Type} [Fintype I] [LinearOrder I]

omit [Fintype I] in
theorem map_gate (σ : K →+* ℂ) (i j : I) (m : Move) :
    (gate i j (old K m)).map σ = gate i j (old ℂ m) := by
  ext a b
  cases m <;> simp [gate,old,apply_ite σ]

theorem map_rows (σ : K →+* ℂ) (zs : List (Act I)) (M : Matrix I I K) :
    (rows M zs).map σ = rows (M.map σ) zs := by
  induction zs generalizing M with
  | nil => rfl
  | cons z zs ih =>
    rw [rows,rows,ih,Matrix.map_mul,map_gate]

theorem map_full (σ : K →+* ℂ) (zs : List (Act I)) :
    (full K zs).map σ = full ℂ zs := by
  unfold full
  rw [map_rows,Matrix.map_one _ (map_zero σ) (map_one σ)]

theorem map_system (σ : K →+* ℂ) (n t : ℕ) (up : Bool) (sel : Mask n) :
    (system K n t up sel).map σ = system ℂ n t up sel := by
  ext a b
  simp only [system,Matrix.map_apply,pack_apply]
  split
  · exact congrFun (congrFun (map_full σ _) _) _
  · exact map_zero σ

section
variable {P : Type} [Fintype P] [DecidableEq P]
def scaled (σ : K →+* ℂ) (M H : Matrix P P K) (p : P → ℝ) :=
  M.map σ * (Matrix.diagonal (fun i => (Real.exp (-p i) : ℂ)) * H.map σ)

theorem unscale (σ : K →+* ℂ) (M H R : Matrix P P K) (hr : H*R=1) (p : P → ℝ) :
    scaled σ M H p * R.map σ * Matrix.diagonal (fun i => (Real.exp (p i) : ℂ)) =
      M.map σ := by
  have he : Matrix.diagonal (fun i => (Real.exp (-p i) : ℂ)) *
      Matrix.diagonal (fun i => (Real.exp (p i) : ℂ)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h (i : P) : (Real.exp (-p i) : ℂ) * (Real.exp (p i) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]
    simp only [h,Matrix.diagonal_one]
  unfold scaled
  rw [Matrix.mul_assoc (M.map σ),Matrix.mul_assoc _ (H.map σ),← Matrix.map_mul,hr,
    Matrix.map_one _ (map_zero σ) (map_one σ),Matrix.mul_one,Matrix.mul_assoc,he,Matrix.mul_one]
end

end
end Global366.SlotEnergy.Component.SymBlock
open Global366.SlotEnergy.Component.SymBlock
#print axioms map_system
#print axioms unscale
