import OrthoPersist
import OrthoFinal

/-! Price and the physical entries for both cross blocks are attached
to the same label and index, independently of the observing place. -/

namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Net
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}

def Owned (A : Net K Z n) (x y c d : K) (r : InfinitePlace K → A.S → ℝ) : Prop :=
  ∀ s : A.S, ∃ (g : Aut K) (i : Fin (n+1)),
    (∀ v, r v s = gs n (costAt x y v g) i.val) ∧
      (((∀ j, A.X (.inr s) (.inl j) = mono n x y c d g i j) ∧
        (∀ j, A.X (.inl j) (.inr s) = 0)) ∨
       ((∀ j, A.X (.inr s) (.inl j) = 0) ∧
        (∀ j, A.X (.inl j) (.inr s) = -mono n d (-y) (-c) x g j i)))

def Balances (A : Net K Z n) (x y : K) (p : Z → Spec) (cl : Z → Aut K)
    (w : State Z n) (r : InfinitePlace K → A.S → ℝ) : Prop :=
  ∀ v z k, subtotal (A.incoming p z) (coordsPrice n (r v) 0) k =
    subtotal (A.outgoing w z) (coordsPrice n (r v) (costAt x y v (cl z))) k

section
variable {I S T : Type} [Fintype I] [Fintype S] [Fintype T]
    [DecidableEq I] [DecidableEq S] [DecidableEq T]

omit [NumberField K] in
theorem old_right (M : Matrix (I ⊕ S) (I ⊕ S) K)
    (B : Matrix T I K) (C : Matrix I T K) (up : Bool) (i : S) (j : I) :
    (older T M * recent S (exchange up B C)) (.inl j) (.inr (.inl i)) =
      M (.inl j) (.inr i) := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
  cases up <;> simp [older,recent,fresh,prior,liftBasis,exchange,Matrix.one_apply]

omit [NumberField K] in
theorem new_left_zero (M : Matrix (I ⊕ S) (I ⊕ S) K)
    (B : Matrix T I K) (C : Matrix I T K) (up : Bool) (hu : up = false)
    (i : T) (j : I) :
    (older T M * recent S (exchange up B C)) (.inr (.inr i)) (.inl j) = 0 := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [hu,older,recent,fresh,prior,liftBasis,exchange,Matrix.one_apply]

omit [NumberField K] in
theorem new_right_zero (M : Matrix (I ⊕ S) (I ⊕ S) K)
    (B : Matrix T I K) (C : Matrix I T K) (up : Bool) (hu : up = true)
    (i : T) (j : I) :
    (older T M * recent S (exchange up B C)) (.inl j) (.inr (.inr i)) = 0 := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [hu,older,recent,fresh,prior,liftBasis,exchange,Matrix.one_apply]

omit [NumberField K] in
theorem new_right (M : Matrix (I ⊕ S) (I ⊕ S) K)
    (B : Matrix T I K) (C : Matrix I T K) (up : Bool) (hu : up = false)
    (hc : ∀ i j : I, M (.inl i) (.inl j) = if i=j then 1 else 0)
    (i : T) (j : I) :
    (older T M * recent S (exchange up B C)) (.inl j) (.inr (.inr i)) = -C j i := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [hu,hc,older,recent,fresh,prior,liftBasis,exchange,Matrix.one_apply]

end

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms old_right
#print axioms new_left_zero
#print axioms new_right_zero
#print axioms new_right
