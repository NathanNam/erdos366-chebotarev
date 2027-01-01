import FlagDet

/-! For a dual reading of the flag blocks, the leading matrix on the
active lifts is unitriangular by blocks. This gives the determinant
from the original active rows, without choosing entries of their lifts. -/
namespace Global366.SlotEnergy.Component
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

def minor (old : I → V) (e : J ≃ I) (read : J → V →ₗ[K] K) : Matrix J J K :=
  Matrix.of fun i j => read j (old (e i))

variable [Fintype I] [Fintype J] {old : I → V} {a : J → V}

theorem minor_det (D : RowBasis K old a) (read : J → V →ₗ[K] K) (p : J → ℕ)
    (h : ∀ i j, p i ≤ p j → read j (a i) = if i = j then 1 else 0) :
    D.determinant * (minor old D.reindex read).det = 1 := by
  let L : Matrix J J K := Matrix.of fun i j => read j (a i)
  have hm : D.change.submatrix id D.reindex * minor old D.reindex read = L := by
    ext i j
    change _ = read j (a i)
    rw [D.coordinates i,map_sum]
    simp only [Matrix.mul_apply,Matrix.submatrix_apply,id_eq,minor,Matrix.of_apply,
      map_smul,smul_eq_mul]
    exact Equiv.sum_comp D.reindex (fun l => D.change i l * read j (old l))
  have hg : ∀ i j, p i ≤ p j → (L - 1) i j = 0 := by
    intro i j hij
    rw [Matrix.sub_apply,Matrix.one_apply]
    exact sub_eq_zero.mpr (h i j hij)
  have hl := flag_unit_det p (L-1) hg
  rw [add_sub_cancel] at hl
  rw [RowBasis.determinant,← Matrix.det_mul,hm,hl]

omit [Fintype I] in
theorem minor_sign (old : I → V) (read : J → V →ₗ[K] K) (e d : J ≃ I) :
    (minor old e read).det = (minor old d read).det ∨
    (minor old e read).det = -(minor old d read).det := by
  let σ : Equiv.Perm J := e.trans d.symm
  have he : minor old e read = (minor old d read).submatrix σ id := by
    ext i j
    simp [minor,σ]
  rw [he,Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

theorem minor_ne_zero (D : RowBasis K old a) (read : J → V →ₗ[K] K) (p : J → ℕ)
    (h : ∀ i j, p i ≤ p j → read j (a i) = if i = j then 1 else 0) (e : J ≃ I) :
    (minor old e read).det ≠ 0 := by
  have hm := minor_det D read p h
  have hn : (minor old D.reindex read).det ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hm
    exact zero_ne_one hm
  rcases minor_sign old read e D.reindex with he|he
  · exact he.symm ▸ hn
  · rw [he]
    exact neg_ne_zero.mpr hn

theorem minor_log [NumberField K] (D : RowBasis K old a) (read : J → V →ₗ[K] K) (p : J → ℕ)
    (h : ∀ i j, p i ≤ p j → read j (a i) = if i = j then 1 else 0) (e : J ≃ I) :
    RowSystem.avgLog D.determinant = -RowSystem.avgLog (minor old e read).det := by
  have hm : D.determinant = 1 / (minor old D.reindex read).det :=
    (eq_div_iff (minor_ne_zero D read p h _)).mpr (minor_det D read p h)
  rw [hm,one_div]
  unfold RowSystem.avgLog
  rw [← neg_div,← sum_neg_distrib]
  apply congrArg (· / (Module.finrank ℚ K : ℝ))
  refine sum_congr rfl fun τ _ => ?_
  rw [map_inv₀,norm_inv,Real.log_inv]
  rcases minor_sign old read e D.reindex with he|he
  · rw [he]
  · rw [he,map_neg,norm_neg]

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.minor_det
#print axioms Global366.SlotEnergy.Component.minor_sign
#print axioms Global366.SlotEnergy.Component.minor_ne_zero
#print axioms Global366.SlotEnergy.Component.minor_log
