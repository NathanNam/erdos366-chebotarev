import SpliceMetric
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! Exact determinant criterion for the volume rules. Elementary
transvections bring any matrix to diagonal form. Three shears transfer
a nonzero diagonal entry to a single pivot, up to a signed swap. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Volume Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000

namespace Adjust
variable {I : Type} [Fintype I] [LinearOrder I]

theorem basic {i j : I} (h : i ≠ j) (z : ℂ) : Built (transvection i j z) := by
  have hd : ∀ k, ‖transvection i j z k k‖ = 1 := by
    intro k
    have hh : ¬(i=k ∧ j=k) := fun he => h (he.1.trans he.2.symm)
    simp [transvection,Matrix.single_apply_of_ne _ _ _ _ _ hh]
  rcases lt_or_gt_of_ne h with ht|ht
  · apply Built.upper _ _ hd
    intro a b hab
    change b < a at hab
    have hh : ¬(i=a ∧ j=b) := by rintro ⟨rfl,rfl⟩; exact ht.not_ge hab.le
    simp [transvection,Matrix.single_apply_of_ne _ _ _ _ _ hh,hab.ne']
  · apply Built.lower _ _ hd
    intro a b hab
    change a < b at hab
    have hh : ¬(i=a ∧ j=b) := by rintro ⟨rfl,rfl⟩; exact ht.not_ge hab.le
    simp [transvection,Matrix.single_apply_of_ne _ _ _ _ _ hh,hab.ne]

theorem basic_list (l : List (TransvectionStruct I ℂ)) :
    Built (l.map TransvectionStruct.toMatrix).prod := by
  induction l with
  | nil =>
    apply Built.upper
    · intro i j h
      change j < i at h
      simp [h.ne']
    · intro i
      simp
  | cons x xs ih =>
    rw [List.map_cons,List.prod_cons]
    exact .product (basic x.hij x.c) ih

def turn (i j : I) (a : ℂ) :=
  transvection i j a * (transvection j i (-a⁻¹) * transvection i j a)

theorem turn_ok {i j : I} (h : i ≠ j) (a : ℂ) : Built (turn i j a) :=
  .product (basic h a) (.product (basic h.symm _) (basic h a))

theorem turn_first {i j : I} (h : i ≠ j) {a : ℂ} (ha : a ≠ 0) (M : Matrix I I ℂ) (b : I) :
    (turn i j a * M) i b = a * M j b := by
  simp only [turn,Matrix.mul_assoc,transvection_mul_apply_same,
    transvection_mul_apply_of_ne _ _ _ _ h,transvection_mul_apply_of_ne _ _ _ _ h.symm]
  field_simp
  ring

theorem turn_second {i j : I} (h : i ≠ j) {a : ℂ} (ha : a ≠ 0) (M : Matrix I I ℂ) (b : I) :
    (turn i j a * M) j b = -a⁻¹ * M i b := by
  simp only [turn,Matrix.mul_assoc,transvection_mul_apply_same,
    transvection_mul_apply_of_ne _ _ _ _ h.symm]
  field_simp
  ring

theorem transfer {i j : I} (h : i ≠ j) (d : I → ℂ) (ha : d i ≠ 0) :
    turn i j (d i) * Matrix.diagonal d =
    turn i j 1 * Matrix.diagonal (fun k => if k=i then 1 else if k=j then d i*d j else d k) := by
  ext a b
  by_cases hi : a=i
  · subst a
    rw [turn_first h ha,turn_first h one_ne_zero]
    by_cases hb : j=b
    · subst b; simp [h.symm]
    · simp [hb]
  by_cases hj : a=j
  · subst a
    rw [turn_second h ha,turn_second h one_ne_zero]
    by_cases hb : i=b
    · subst b; simp [ha]
    · simp [hb]
  simp only [turn,Matrix.mul_assoc,transvection_mul_apply_of_ne _ _ _ _ hi,
    transvection_mul_apply_of_ne _ _ _ _ hj]
  by_cases hb : a=b
  · subst b; simp [hi,hj]
  · simp [hb]

theorem reduce (j : I) (S : Finset I) (hj : j ∉ S) (d : I → ℂ)
    (h : ‖(Matrix.diagonal d).det‖ = 1) (ho : ∀ i, i ∉ S → i ≠ j → d i = 1) :
    Built (Matrix.diagonal d) := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    have hu : ‖d j‖ = 1 := by
      rw [Matrix.det_diagonal,Finset.prod_eq_single_of_mem j (mem_univ j)
        (fun i _ hi => ho i (notMem_empty _) hi)] at h
      exact h
    apply Built.upper
    · intro a b hab
      change b < a at hab
      simp [hab.ne']
    · intro i
      by_cases hi : i = j
      · subst i; simpa using hu
      · simp [ho i (notMem_empty _) hi]
  | @insert i S hi ih =>
    have hn : i ≠ j := by rintro rfl; simp at hj
    have ha : d i ≠ 0 := by
      intro hz
      rw [Matrix.det_diagonal,Finset.prod_eq_zero (mem_univ i) hz,norm_zero] at h
      exact zero_ne_one h
    have he := transfer hn d ha
    apply Built.cancel (turn_ok hn (d i))
    rw [he]
    refine Built.product (turn_ok hn 1) (ih (fun hm => hj (mem_insert_of_mem hm)) _ ?_ ?_)
    · have ht := congrArg Matrix.det he
      simp only [Matrix.det_mul,turn,det_transvection_of_ne _ _ hn,
        det_transvection_of_ne _ _ hn.symm,one_mul] at ht
      rwa [← ht]
    · intro a hS hj'
      by_cases he' : a=i
      · simp [he']
      · simp [he',hj',ho a (by simp [he',hS]) hj']

theorem criterion (M : Matrix I I ℂ) (h : ‖M.det‖ = 1) : Built M := by
  obtain ⟨L,R,d,he⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  rw [he] at h ⊢
  simp only [Matrix.det_mul,TransvectionStruct.det_toMatrix_prod,one_mul,mul_one] at h
  refine .product (.product (basic_list L) ?_) (basic_list R)
  cases isEmpty_or_nonempty I with
  | inl _ =>
    apply Built.upper
    · intro i; exact isEmptyElim i
    · intro i; exact isEmptyElim i
  | inr hx =>
    obtain ⟨j⟩ := hx
    exact reduce j (univ.erase j) (notMem_erase _ _) d h
      (fun i hi hne => False.elim (hi (mem_erase.mpr ⟨hne,mem_univ _⟩)))
end Adjust

variable {I : Type} [Fintype I]

theorem built_of_unit {M : Matrix I I ℂ} (h : ‖M.det‖ = 1) : Built M := by
  let _ : LinearOrder I := Guide.rankOrder (fun _ => 0)
  apply Adjust.criterion
  rw [det_change _ (inferInstanceAs (DecidableEq I))] at h
  exact h

theorem adjusted (M : Matrix I I ℂ) (h : Built M) (r c : I → ℝ)
    (hs : ∑ i, r i = ∑ i, c i) :
    Built (Matrix.of fun i j => (Real.exp (-r i) : ℂ) * M i j * (Real.exp (c j) : ℂ)) := by
  have hm : (Matrix.of fun i j => (Real.exp (-r i) : ℂ) * M i j * (Real.exp (c j) : ℂ)) =
      Matrix.diagonal (fun i => (Real.exp (-r i) : ℂ)) * M *
      Matrix.diagonal (fun j => (Real.exp (c j) : ℂ)) := by
    ext i j
    rw [Matrix.of_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rw [hm]
  apply built_of_unit
  rw [Matrix.det_mul,Matrix.det_mul,norm_mul,norm_mul,h.norm_det,mul_one,
    Matrix.det_diagonal,Matrix.det_diagonal,norm_prod,norm_prod]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [← Real.exp_sum,← Real.exp_sum,Finset.sum_neg_distrib,hs,← Real.exp_add,
    neg_add_cancel,Real.exp_zero]

end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms built_of_unit
#print axioms adjusted
