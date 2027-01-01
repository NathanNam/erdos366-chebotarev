import ChainEnd

/-! One scalar schedule for each of the n+1 symmetric coordinates. All
surviving lines share a single block. Every residual line gets its own
block and the order within each scalar schedule is preserved. -/
namespace Global366.SlotEnergy.Component.SymBlock
open Chain GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev Residue (n t : ℕ) (up : Bool) := {j : Lines t // j ≠ Chain.keep t up} × Fin (n+1)
abbrev Positions (n t : ℕ) (up : Bool) := Coord n (Residue n t up)

variable (n t : ℕ) (up : Bool)

def layout : Positions n t up ≃ Lines t × Fin (n+1) where
  toFun := Sum.elim (fun i => (Chain.keep t up,i)) (fun r => (r.1.val,r.2))
  invFun x := if h : x.1 = Chain.keep t up then .inl x.2 else .inr (⟨x.1,h⟩, x.2)
  left_inv := by
    rintro (i | ⟨⟨j,h⟩,i⟩)
    · simp
    · simp [h]
  right_inv := by
    rintro ⟨j,i⟩
    by_cases h : j = Chain.keep t up
    · simp [h]
    · simp [h]

@[simp] theorem layout_inl (i : Fin (n+1)) :
    layout n t up (.inl i) = (Chain.keep t up, i) := rfl

@[simp] theorem layout_inr (r : Residue n t up) :
    layout n t up (.inr r) = (r.1.val, r.2) := rfl

def rank (x : Lines t × Fin (n+1)) := x.1.val * (n+1) + x.2.val

theorem rank_line {x y : Lines t × Fin (n+1)} (h : rank n t x ≤ rank n t y) :
    x.1 ≤ y.1 := by
  by_contra! hn
  have hm := Nat.mul_le_mul_right (n+1) (show y.1.val + 1 ≤ x.1.val from hn)
  rw [Nat.add_mul,one_mul] at hm
  unfold rank at h
  omega

theorem rank_inj : Function.Injective (rank n t) := by
  intro x y h
  have he := le_antisymm (rank_line n t h.le) (rank_line n t h.ge)
  apply Prod.ext he
  apply Fin.ext
  unfold rank at h
  rw [he] at h
  exact Nat.add_left_cancel h

def representative : Option (Residue n t up) → Lines t × Fin (n+1)
  | none => (Chain.keep t up,0)
  | some r => (r.1.val, r.2)

theorem representative_inj : Function.Injective (representative n t up) := by
  rintro (_ | ⟨⟨j,h⟩,i⟩) (_ | ⟨⟨k,e⟩,l⟩) he
  · rfl
  · exact (e (congrArg Prod.fst he).symm).elim
  · exact (h (congrArg Prod.fst he)).elim
  · have h1 : j = k := congrArg Prod.fst he
    have h2 : i = l := congrArg Prod.snd he
    subst k l
    rfl

def priority : Option (Residue n t up) → ℕ := rank n t ∘ representative n t up

theorem priority_inj : Function.Injective (priority n t up) :=
  (rank_inj n t).comp (representative_inj n t up)

theorem rep_line (a : Positions n t up) :
    (representative n t up (block a)).1 = (layout n t up a).1 := by
  cases a <;> rfl

theorem priority_line (a b : Positions n t up)
    (h : priorities n (priority n t up) a ≤ priorities n (priority n t up) b) :
    (layout n t up a).1 ≤ (layout n t up b).1 := by
  rw [← rep_line,← rep_line]
  exact rank_line n t h

@[instance_reducible] def positionOrder : LinearOrder (Positions n t up) :=
  LinearOrder.lift' (rank n t ∘ layout n t up)
    ((rank_inj n t).comp (layout n t up).injective)

theorem order_line :
    letI : LE (Positions n t up) := (positionOrder n t up).toLE
    ∀ a b : Positions n t up, a ≤ b → (layout n t up a).1 ≤ (layout n t up b).1 := by
  intro a b h
  exact rank_line n t h

end
end Global366.SlotEnergy.Component.SymBlock
open Global366.SlotEnergy.Component.SymBlock
#print axioms layout
#print axioms priority_inj
#print axioms priority_line
#print axioms order_line
