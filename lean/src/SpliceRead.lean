import SpliceLayout
import SpliceEvent

/-! A new exchange is conjugated in the observing basis. Multiplication
cancels the old read-back basis, leaving one physical product with a
single inverse substitution on its output. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

variable {I S J K : Type} [Fintype I] [Fintype S] [Fintype J]
    [DecidableEq I] [DecidableEq S] [DecidableEq J] [Field K]

omit [Fintype I] [Fintype S] [Fintype J] [DecidableEq I] in
theorem older_lift (H : Matrix I I K) :
    older J (liftBasis S H) = liftBasis (S ⊕ J) H := by
  ext i j
  rcases i with (i|i|i) <;> rcases j with (j|j|j) <;>
    simp [older,liftBasis,prior,Matrix.one_apply]

omit [Fintype I] [Fintype S] [Fintype J] [DecidableEq I] in
theorem recent_lift (H : Matrix I I K) :
    recent S (liftBasis J H) = liftBasis (S ⊕ J) H := by
  ext i j
  rcases i with (i|i|i) <;> rcases j with (j|j|j) <;>
    simp [recent,liftBasis,fresh,prior,Matrix.one_apply]

omit [DecidableEq I] [DecidableEq S] in
theorem older_mul (M N : Matrix (I ⊕ S) (I ⊕ S) K) :
    older J (M*N) = older J M * older J N := by
  unfold older
  rw [Matrix.submatrix_mul_equiv]
  simp [liftBasis,Matrix.fromBlocks_multiply]

omit [DecidableEq I] [DecidableEq J] in
theorem recent_mul (M N : Matrix (I ⊕ J) (I ⊕ J) K) :
    recent S (M*N) = recent S M * recent S N := by
  unfold recent
  rw [Matrix.submatrix_mul_equiv]
  simp [liftBasis,Matrix.fromBlocks_multiply]

theorem lift_inv {H R : Matrix I I K} (hr : H*R=1) :
    liftBasis S H * liftBasis S R = 1 := by
  simp [liftBasis,Matrix.fromBlocks_multiply,hr]

theorem telescope (M : Matrix (I ⊕ S) (I ⊕ S) K) (N : Matrix (I ⊕ J) (I ⊕ J) K)
    {H R : Matrix I I K} (hr : R*H=1) :
    older J (M * liftBasis S R) * recent S (liftBasis J H * N * liftBasis J R) =
      older J M * recent S N * liftBasis (S ⊕ J) R := by
  rw [older_mul,older_lift,recent_mul,recent_mul,recent_lift,recent_lift,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (older J M) _ (liftBasis _ H),
      lift_inv hr,Matrix.mul_one]

end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms telescope
