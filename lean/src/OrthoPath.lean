import SpliceFloor

/-! Entries between scalar coordinates have at most one contraction
through the symmetric block. No product over the length of the schedule. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Finset
variable {I S T : Type} [Fintype I] [Fintype S] [Fintype T]
    [DecidableEq I] [DecidableEq S] [DecidableEq T]

def Paths (M : Matrix (I ⊕ S) (I ⊕ S) K) : Prop :=
  ∀ s t : S, M (.inr s) (.inr t) = 0 ∨
    (s=t ∧ M (.inr s) (.inr t) = 1) ∨
    M (.inr s) (.inr t) = ∑ l : I, M (.inr s) (.inl l) * M (.inl l) (.inr t)

omit [NumberField K] in
theorem paths_add (M : Matrix (I ⊕ S) (I ⊕ S) K)
    (B : Matrix T I K) (C : Matrix I T K) (up : Bool)
    (hc : ∀ i j : I, M (.inl i) (.inl j) = if i=j then 1 else 0)
    (hp : Paths M) :
    Paths (older T M * recent S (exchange up B C)) := by
  rintro (s|s) (t|t)
  · cases up <;> simpa [Matrix.mul_apply,Fintype.sum_sum_type,older,recent,fresh,prior,
      liftBasis,exchange,Matrix.one_apply] using hp s t
  · cases up
    · right
      right
      simp [Matrix.mul_apply,Fintype.sum_sum_type,older,recent,fresh,prior,
        liftBasis,exchange,Matrix.one_apply,hc]
    · left
      simp [Matrix.mul_apply,Fintype.sum_sum_type,older,recent,fresh,prior,
        liftBasis,exchange,Matrix.one_apply]
  · left
    cases up <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,older,recent,fresh,prior,
      liftBasis,exchange,Matrix.one_apply]
  · by_cases h : s = t
    · right
      left
      subst t
      cases up <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,older,recent,fresh,prior,
        liftBasis,exchange,Matrix.one_apply]
    · left
      cases up <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,older,recent,fresh,prior,
        liftBasis,exchange,Matrix.one_apply,h]

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms paths_add
