import FlagEnd

/-! A two-line comparison in block coordinates. Both source/sink sorting
and the acted-on coordinate in an increase or decrease are covered.
At any cut the active rows carry the project's actual RowBasis. -/
namespace Global366.SlotEnergy.Component
namespace TwoLines
open Finset Submodule
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

inductive Move where
  | scalar
  | increase
  | decrease
  deriving DecidableEq

variable (K : Type) [Field K] (m : Move) (a b : ℕ)

/-- Matrix of the map on row vectors. Scalar and decrease use
(x,y) ↦ (x,y-x), increase uses (x,y) ↦ (y,x+y). -/
def old : Matrix (Fin 2) (Fin 2) K :=
  if m = .increase then !![0,1;1,1] else !![1,-1;0,1]

theorem action (x y : K) :
    Matrix.vecMul ![x,y] (old K m) =
      if m = .increase then ![y,x+y] else ![x,y-x] := by
  funext i
  cases m <;> fin_cases i <;> simp [old,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> ring

def incoming : Fin 2 → ℕ := ![a,b]
def outgoing : Fin 2 → ℕ := ![min a b,max a b]
def reorder : Equiv.Perm (Fin 2) :=
  if b < a then Equiv.swap 0 1 else Equiv.refl _

theorem perm_orders (i : Fin 2) :
    outgoing a b i = incoming a b (reorder a b i) := by
  by_cases h : b < a
  · fin_cases i <;> simp [incoming,outgoing,reorder,h,min_eq_right h.le,max_eq_left h.le]
  · have hh := le_of_not_gt h
    fin_cases i <;> simp [incoming,outgoing,reorder,h,min_eq_left hh,max_eq_right hh]

/-- The minimum uses both lines. The maximum is lifted using the
larger input, with the second one chosen in case of a tie. -/
def change : Matrix (Fin 2) (Fin 2) K :=
  if m = .increase then
    if b < a then !![-1,1;1,0] else !![-1,1;0,1]
  else
    if b < a then !![1,1;-1,0] else !![1,1;0,1]

def output : Matrix (Fin 2) (Fin 2) K := change K m a b * old K m

theorem old_free : LinearIndependent K (old K m).row := by
  have h : (old K m).det ≠ 0 := by
    cases m <;> simp [old,Matrix.det_fin_two]
  exact Matrix.linearIndependent_rows_of_det_ne_zero h

theorem triangular (i j : Fin 2) (h : i ≤ j) :
    output K m a b i j = if i = j then 1 else 0 := by
  by_cases hl : b < a <;> cases m <;> fin_cases i <;> fin_cases j <;>
    simp [output,change,old,hl,Matrix.mul_apply,Fin.sum_univ_two] at h ⊢

theorem supported (i j : Fin 2) (h : incoming a b j < outgoing a b i) :
    change K m a b i j = 0 := by
  by_cases hl : b < a <;> cases m <;> fin_cases i <;> fin_cases j <;>
    simp [change,hl,incoming,outgoing] at h ⊢ <;> omega

theorem upper (i j : Fin 2) (h : j < i) :
    change K m a b i (reorder a b j) = 0 := by
  by_cases hl : b < a <;> cases m <;> fin_cases i <;> fin_cases j <;>
    simp [change,reorder,hl] at h ⊢

theorem diagonal (i : Fin 2) :
    change K m a b i (reorder a b i) ^ 2 = 1 := by
  by_cases hl : b < a <;> cases m <;> fin_cases i <;> simp [change,reorder,hl]

abbrev Active (q : Fin 2 → ℕ) (k : ℕ) := {i // k ≤ q i}

def matchAt (k : ℕ) : Active (outgoing a b) k ≃ Active (incoming a b) k :=
  (reorder a b).subtypeEquiv fun i => by rw [perm_orders]

def activeChange (k : ℕ) : Matrix (Active (outgoing a b) k) (Active (incoming a b) k) K :=
  (change K m a b).submatrix Subtype.val Subtype.val

theorem det_square (k : ℕ) :
    ((activeChange K m a b k).submatrix id (matchAt a b k)).det ^ 2 = 1 := by
  have hh : ((activeChange K m a b k).submatrix id (matchAt a b k)).IsUpperTriangular :=
    fun i j h => upper K m a b i.val j.val h
  rw [Matrix.det_of_isUpperTriangular hh,← Finset.prod_pow]
  exact prod_eq_one fun i _ => diagonal K m a b i.val

theorem coordinate (k : ℕ) (i : Active (outgoing a b) k) :
    (output K m a b).row i.val =
    ∑ j : Active (incoming a b) k, activeChange K m a b k i j • (old K m).row j.val := by
  have he := Fintype.sum_subtype_add_sum_subtype (fun j => k ≤ incoming a b j)
    (fun j => change K m a b i.val j • (old K m).row j)
  have hz : (∑ j : {j // ¬k ≤ incoming a b j},
      change K m a b i.val j.val • (old K m).row j.val) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [supported K m a b i.val j.val ((lt_of_not_ge j.property).trans_le i.property),zero_smul]
  rw [hz,add_zero] at he
  refine Eq.trans ?_ he.symm
  funext j
  simp only [Matrix.row,output,Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

private def witnessDet {J : Type} [Fintype J] (M : Matrix J J K) := M.det

private theorem witnessDet_eq {J : Type} [Fintype J] [DecidableEq J] (M : Matrix J J K) :
    witnessDet K M = M.det := by
  unfold witnessDet
  congr 1

def basis (k : ℕ) :
    RowBasis K (atLevel (incoming a b) (old K m).row k)
      (atLevel (outgoing a b) (output K m a b).row k) where
  reindex := matchAt a b k
  change := activeChange K m a b k
  independent := (old_free K m).comp _ Subtype.val_injective
  coordinates := coordinate K m a b k
  nonzero := by
    intro h
    change witnessDet K ((activeChange K m a b k).submatrix id (matchAt a b k)) = 0 at h
    rw [witnessDet_eq] at h
    have hs := det_square K m a b k
    rw [h,zero_pow (by decide : 2 ≠ 0)] at hs
    exact zero_ne_one hs

theorem basis_sign (k : ℕ) :
    (basis K m a b k).determinant = 1 ∨ (basis K m a b k).determinant = -1 := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [one_pow]
  change witnessDet K ((activeChange K m a b k).submatrix id (matchAt a b k)) ^ 2 = 1
  rw [witnessDet_eq]
  exact det_square K m a b k

def heads (K : Type) [Field K] : Fin 2 → Fin 2 → K :=
  (1 : Matrix (Fin 2) (Fin 2) K).row

theorem heads_free : LinearIndependent K (heads K) :=
  Matrix.linearIndependent_rows_of_det_ne_zero
    (show (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 from by rw [Matrix.det_one]; exact one_ne_zero)

theorem leads (k : ℕ) :
    Leads Fin.val (fun i : Active (outgoing a b) k => i.val.val)
      (atLevel (outgoing a b) (output K m a b).row k)
      (atLevel (outgoing a b) (heads K) k) := by
  constructor
  · intro i j hj
    have h : i.val < j := hj
    exact (triangular K m a b _ _ h.le).trans (ite_eq_right h.ne)
  intro i
  funext j
  rw [piece_apply]
  change (if j.val = i.val.val then output K m a b i.val j else 0) =
    (1 : Matrix (Fin 2) (Fin 2) K) i.val j
  rw [Matrix.one_apply]
  by_cases h : i.val = j
  · subst j
    simp [triangular K m a b i.val i.val le_rfl]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (Fin.ext h'.symm))]

/-- The computed minimum and maximum are the actual graded orders. -/
theorem adapted :
    Adapted Fin.val (old K m).row (incoming a b) (heads K) (outgoing a b) := by
  intro k _ t
  have he : level K (old K m).row (incoming a b) k =
      level K (output K m a b).row (outgoing a b) k :=
    (basis K m a b k).span_eq
  rw [he]
  let A := atLevel (outgoing a b) (output K m a b).row k
  let W := span K {v | ∃ i, k ≤ outgoing a b i ∧ i.val = t ∧ heads K i = v}
  have hh := leads K m a b k
  have hi : LinearIndependent K (atLevel (outgoing a b) (heads K) k) :=
    (heads_free K).comp _ Subtype.val_injective
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    have hx' := earlier_span hh hi hx.1 hx.2
    have hl : span K {v | ∃ i : Active (outgoing a b) k, i.val.val < t+1 ∧ A i = v} ≤
        W.comap (piece K Fin.val t) := by
      apply span_le.mpr
      rintro _ ⟨i,hj,rfl⟩
      change piece K Fin.val t (A i) ∈ W
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with h|h
      · have e : piece K Fin.val t (A i) = heads K i.val := by
          rw [← h]
          exact hh.head i
        rw [e]
        exact subset_span ⟨i.val,i.property,h,rfl⟩
      · have hz : piece K Fin.val t (A i) = 0 := piece_zero (hh.support i) h
        rw [hz]
        exact W.zero_mem
    exact hl hx'
  · apply span_le.mpr
    rintro _ ⟨i,hi',rfl,rfl⟩
    let j : Active (outgoing a b) k := ⟨i,hi'⟩
    exact ⟨A j,⟨subset_span ⟨j,rfl⟩, hh.support j⟩,hh.head j⟩

/-- Any other compatible lift gives the same absolute determinant,
even when the change-of-basis witness uses another reindexing. -/
theorem any_lift [NumberField K] (k : ℕ)
    (A : Active (outgoing a b) k → Fin 2 → K)
    (D : RowBasis K (atLevel (incoming a b) (old K m).row k) A)
    (h : Leads Fin.val (fun i : Active (outgoing a b) k => i.val.val)
      A (atLevel (outgoing a b) (heads K) k))
    (τ : K →ₐ[ℚ] ℂ) :
    ‖τ D.determinant‖ = 1 := by
  have hi : LinearIndependent K (atLevel (outgoing a b) (heads K) k) :=
    (heads_free K).comp _ Subtype.val_injective
  have hl := lift_difference (leads K m a b k) hi h
    ((basis K m a b k).span_eq.symm.trans D.span_eq)
  rw [← lift_det_norm (basis K m a b k) D τ rfl (fun i => i.val.val) hl]
  rcases basis_sign K m a b k with h'|h' <;> rw [h'] <;> simp

/-- The active old rows, already in output coordinates, restricted to
the active output columns. -/
def inputMinor (k : ℕ) : Matrix (Active (outgoing a b) k) (Active (outgoing a b) k) K :=
  (old K m).submatrix (fun i => (matchAt a b k i).val) Subtype.val

def outputMinor (k : ℕ) : Matrix (Active (outgoing a b) k) (Active (outgoing a b) k) K :=
  (output K m a b).submatrix Subtype.val Subtype.val

def matchingChange (k : ℕ) : Matrix (Active (outgoing a b) k) (Active (outgoing a b) k) K :=
  (activeChange K m a b k).submatrix id (matchAt a b k)

/-- Explicit product for use when assembling comparisons by blocks. -/
theorem factor (k : ℕ) :
    matchingChange K m a b k * inputMinor K m a b k = outputMinor K m a b k := by
  ext i j
  have h := congrFun (coordinate K m a b k i) j.val
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  refine Eq.trans ?_ h.symm
  rw [Matrix.mul_apply]
  exact Equiv.sum_comp (matchAt a b k)
    (fun t => activeChange K m a b k i t * (old K m).row t.val j.val)

theorem change_upper (k : ℕ) :
    (matchingChange K m a b k).IsUpperTriangular ∧
      ∀ i, (matchingChange K m a b k i i)^2 = 1 :=
  ⟨fun i j h => upper K m a b i.val j.val h,fun i => diagonal K m a b i.val⟩

theorem output_lower (k : ℕ) :
    (outputMinor K m a b k).IsLowerTriangular ∧
      ∀ i, outputMinor K m a b k i i = 1 := by
  constructor
  · intro i j hij
    have h : i.val < j.val := hij
    exact (triangular K m a b _ _ h.le).trans (ite_eq_right h.ne)
  · intro i
    exact (triangular K m a b i.val i.val le_rfl).trans (ite_eq_left rfl)

theorem input_sign (k : ℕ) :
    (inputMinor K m a b k).det = 1 ∨ (inputMinor K m a b k).det = -1 := by
  obtain ⟨hl,hd⟩ := output_lower K m a b k
  have h := congrArg Matrix.det (factor K m a b k)
  rw [Matrix.det_mul,Matrix.det_of_isLowerTriangular _ hl,prod_eq_one (fun i _ => hd i)] at h
  have hh := congrArg (fun z : K => z ^ 2) h
  have hm : (matchingChange K m a b k).det ^ 2 = 1 := det_square K m a b k
  rw [mul_pow,hm,one_mul] at hh
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hh

end
end TwoLines
end Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.TwoLines
#print axioms action
#print axioms perm_orders
#print axioms triangular
#print axioms supported
#print axioms basis
#print axioms basis_sign
#print axioms adapted
#print axioms any_lift
#print axioms factor
#print axioms change_upper
#print axioms output_lower
#print axioms input_sign
