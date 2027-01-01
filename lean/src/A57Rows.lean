import D57Source

namespace Erdos366.Affine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix MvPolynomial Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Hermite Erdos366.Phase Erdos366.Score

variable {n K : Type} [Field K] [Fintype n] (A : Subring K)
variable (B : Matrix n n K) (r : n → K)
  (hb : ∀ i j, B i j ∈ A) (hr : ∀ i, r i ∈ A)

/-- The variables in these rows are the input sensors, including their
head phases. Neither the row coefficients nor the offsets depend on them. -/
def rows (i : n) : MvPolynomial n A :=
  X i + (∑ j, C (⟨B i j,hb i j⟩ : A) * X j) + C (⟨r i,hr i⟩ : A)

theorem rows_degree (i : n) :
    (rows A B r hb hr i).totalDegree ≤ 1 := by
  unfold rows
  refine (totalDegree_add _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le (totalDegree_X i).le ?_))
    ((totalDegree_C _).le.trans (Nat.zero_le _)))
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro j _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,totalDegree_X,zero_add]

theorem rows_eval (x : n → K) (i : n) :
    eval₂ A.subtype x (rows A B r hb hr i) =
      x i + (∑ j, B i j * x j) + r i := by
  simp only [rows,eval₂_add,eval₂_sum,eval₂_mul,eval₂_X,eval₂_C]
  rfl

variable [DecidableEq n] [Algebra ℚ K]

/-- The matrix is chosen before any sensor values. The only condition on
the subring besides the displayed coefficients is that it contains ℚ. -/
theorem integral_rows (hq : ∀ q, algebraMap ℚ K q ∈ A)
    (Z : Matrix n n K) (hZ : ∀ i j, Z i j ∈ A) (a : K) (ha : a ∈ A) (b : ℕ)
    (hB : ∀ i j, B i j ∈ A) (hR : ∀ i, r i ∈ A) :
    ∃ T : Matrix (n → Fin (b^2)) (n → Fin (Fintype.card n * (b^2-1)+1)) K,
      (∀ j k, T j k ∈ A) ∧ ∀ x : n → K,
      T *ᵥ (fun k => ∏ i, x i ^ (k i).val) =
        fun j => a^b * hermiteR b (fun i => x i + (∑ k, B i k * x k) + r i)
          Z (indexOf b j) := by
  let : Algebra ℚ A := ((algebraMap ℚ K).codRestrict A hq).toAlgebra
  let Z₀ : Matrix n n A := fun i j => ⟨Z i j,hZ i j⟩
  obtain ⟨T,hT⟩ := one_matrix b (rows A B r hB hR) Z₀ (⟨a,ha⟩ : A)
    (rows_degree A B r hB hR)
  refine ⟨T.map A.subtype,fun j k => (T j k).property,fun x => ?_⟩
  rw [hT A.subtype x]
  simp only [rows_eval]
  rfl

end
end Erdos366.Affine
