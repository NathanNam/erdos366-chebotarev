import P18Source

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false

variable (E : Type) [Field E] {J V : Type} [AddCommGroup V] [Module E V]

def level (q : J → ℕ) (l : ℕ) (b : J → V) :=
  Submodule.span E (Set.range (fun j : {j // l ≤ q j} => b j.val))

def Moves (q : J → ℕ) (b c : J → V) : Prop :=
  LinearIndependent E b ∧ LinearIndependent E c ∧ ∀ l, level E q l b = level E q l c

def Single [Fintype J] (q : J → ℕ) (b c : J → V) : Prop :=
  ∃ (i : J) (d : J → E), d i ≠ 0 ∧ (∀ j, q j < q i → d j = 0) ∧
    (∀ j, j ≠ i → c j = b j) ∧ c i = ∑ j, d j • b j
end
end Erdos366.Flag
