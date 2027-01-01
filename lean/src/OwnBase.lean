import PaceEnd

/-! In the coordinates of the selected class, the input and output
orders are exchanged on each selected pair. No dummy lines are needed. -/
namespace Global366.SlotEnergy.Component.Splice.Own
open Matrix Chain Volume Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {I : Type} (s : I → Prop)

abbrev J := {i // s i}
abbrev Both := I ⊕ J s

def flip : Both s → Both s :=
  Sum.elim (fun i => if h : s i then .inr ⟨i,h⟩ else .inl i)
    (fun j => .inl j.val)

theorem twice : Function.Involutive (flip s) := by
  rintro (i|j)
  · by_cases h : s i <;> simp [flip,h]
  · simp [flip,j.property]

def swap : Equiv.Perm (Both s) := ⟨flip s,flip s,twice s,twice s⟩

theorem at_left (i : I) (hi : s i) : swap s (.inl i) = .inr ⟨i,hi⟩ := by
  simp [swap,flip,hi]

theorem at_off (i : I) (hi : ¬s i) : swap s (.inl i) = .inl i := by
  simp [swap,flip,hi]

theorem at_right (j : J s) : swap s (.inr j) = .inl j.val := rfl

def q (a b : I → ℕ) : Both s → ℕ := Sum.elim a (fun j => b j.val)
def o (a b : I → ℕ) : Both s → ℕ := Sum.elim b (fun j => a j.val)

theorem orders (a b : I → ℕ) (off : ∀ i, ¬ s i → b i = a i) (z : Both s) :
    o s a b z = q s a b (swap s z) := by
  cases z with
  | inr j => rfl
  | inl i =>
    by_cases h : s i
    · rw [at_left s i h]
      rfl
    · rw [at_off s i h]
      exact off i h

variable [DecidableEq I]
def P (K : Type) [Field K] (s : I → Prop) : Matrix I (J s) K :=
  Matrix.of fun i j => if i = j.val then 1 else 0

def D (K : Type) [Field K] (s : I → Prop) : Matrix I I K :=
  Matrix.diagonal fun i => if s i then 0 else 1

def U (K : Type) [Field K] (s : I → Prop) (up : Bool) : Matrix (Both s) (Both s) K :=
  if up then Matrix.fromBlocks 1 0 (P K s)ᵀ 1
  else Matrix.fromBlocks 1 (-(P K s)) 0 1

def C (K : Type) [Field K] (s : I → Prop) (up : Bool) : Matrix (Both s) (Both s) K :=
  if up then Matrix.fromBlocks (D K s) (P K s) (-(P K s)ᵀ) 1
  else Matrix.fromBlocks 1 (P K s) (-(P K s)ᵀ) 0

end
end Global366.SlotEnergy.Component.Splice.Own
open Global366.SlotEnergy.Component.Splice.Own
#print axioms twice
#print axioms orders
