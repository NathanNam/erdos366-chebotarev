import SpliceIdeal

/-! The initial symmetric corner stays the identity. It creates a
constraint on the size of the operator after diagonal correction. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
open Interlace GainLink.Packet
set_option maxHeartbeats 5000000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Finset GainLink SymStep

variable {I S T : Type} [Fintype I] [Fintype S] [Fintype T]
    [DecidableEq I] [DecidableEq S] [DecidableEq T]

omit [NumberField K] in
theorem corner_mul (M : Matrix (I ⊕ S) (I ⊕ S) K)
    (B : Matrix T I K) (C : Matrix I T K) (up : Bool) (i j : I) :
    (older T M * recent S (exchange up B C)) (.inl i) (.inl j) =
      M (.inl i) (.inl j) := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
  cases up <;> simp [older,recent,fresh,prior,liftBasis,exchange,Matrix.one_apply]

namespace Net

def Corner (A : Net K Z n) :=
  ∀ i j : Fin (n+1), A.X (.inl i) (.inl j) = if i=j then 1 else 0

theorem corner_extend (A : Net K Z n) (h : A.Corner)
    (x y c d : K) (p : Z → Spec) (cl : Z → Aut K) (v : State Z n)
    (es : List (Event (Aut K))) :
    (extend p cl x y c d A v es).Corner := by
  induction es generalizing v A with
  | nil => exact h
  | cons e es ih =>
    rw [extend]
    apply ih
    intro i j
    exact (corner_mul A.X (pick (e.Selected p cl n) (mono n x y c d e.who))
      (place (e.Selected p cl n) (mono n d (-y) (-c) x e.who)) e.up i j).trans (h i j)

theorem corner_matrix (x y c d : K) (p : Z → Spec) (cl : Z → Aut K)
    (n : ℕ) (es : List (Event (Aut K))) :
    (matrix n p cl x y c d es).Corner := by
  apply corner_extend
  intro i j
  simp [beginNet,Matrix.one_apply]

variable {A : Net K Z n}

theorem pure_row (h : A.Corner) (τ : K →ₐ[ℚ] ℂ) (r : A.S → ℝ) :
    let j : Coord n A.S := .inl (Fin.last n)
    Inputs.idealRow (fun i => rescale A.X τ r j i) j = (hexScale:ℂ)^n := by
  let j := Fin.last n
  have he (i : Fin (n+1)) : rescale A.X τ r (.inl j) (.inl i) =
      if j=i then 1 else 0 := by
    simp [rescale,coordsPrice,extras,h j i,j,gs,apply_ite τ]
  change (∑ i : Fin (n+1), rescale A.X τ r (.inl j) (.inl i) *
    entry n i.val n (hexA 1 0) (hexB 0) (hexA 0 1) (hexB 1)) = _
  simp only [he,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true]
  rw [show hexB 0 = 0 by simp [hexB],Fin.val_last,entry_diag]
  simp [hexA]

end Net
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Net.corner_matrix
#print axioms Net.pure_row
