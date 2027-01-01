import OwnBase

/-! After the pairwise matching, C has diagonal +1 on V and -1
on W. Its only possible nondiagonal entries go from the earlier
block to the later block in a two-block priority. -/
namespace Global366.SlotEnergy.Component.Splice.Own
open Matrix Chain Volume Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {I : Type} [DecidableEq I] (K : Type) [Field K] (s : I → Prop)

def rank (up : Bool) : Both s → ℕ :=
  Sum.elim (fun _ => if up then 1 else 0) (fun _ => if up then 0 else 1)

theorem sign (up : Bool) (i : Both s) :
    C K s up i (swap s i) = Sum.elim (fun _ => (1:K)) (fun _ => (-1:K)) i := by
  rcases i with i|j
  · by_cases h : s i
    · rw [at_left s _ h]
      cases up <;> simp [C,P]
    · rw [at_off s _ h]
      cases up <;> simp [C,D,h]
  · rw [at_right]
    cases up <;> simp [C,P]

theorem zero_off (up : Bool) (i j : Both s) (hne : i ≠ j)
    (hle : rank s up j ≤ rank s up i) :
    C K s up i (swap s j) = 0 := by
  rcases i with i|i <;> rcases j with j|j
  · have he : i ≠ j := fun h => hne (congrArg Sum.inl h)
    by_cases hj : s j
    · rw [at_left s _ hj]
      cases up <;> simp [C,P,he]
    · rw [at_off s _ hj]
      cases up <;> simp [C,D,he]
  · rw [at_right]
    cases up
    · simp [rank] at hle
    · by_cases he : i = j.val
      · subst i
        simp [C,D,j.property]
      · simp [C,D,he]
  · cases up
    · by_cases hj : s j
      · rw [at_left s _ hj]
        simp [C]
      · have he : j ≠ i.val := fun h => hj (h.symm ▸ i.property)
        rw [at_off s _ hj]
        simp [C,P,he]
    · simp [rank] at hle
  · have he : j.val ≠ i.val := fun h => hne (congrArg Sum.inr (Subtype.ext h.symm))
    rw [at_right]
    cases up <;> simp [C,P,he]

end
end Global366.SlotEnergy.Component.Splice.Own
open Global366.SlotEnergy.Component.Splice.Own
#print axioms zero_off
#print axioms sign
