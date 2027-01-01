import PivotGradeSpan
import PivotChainBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
open GainLink.Packet GainLink NumberField Finset Interlace Station Submodule Chain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
variable {K I J : Type} [Field K] {k n v : ℕ}

variable [Fintype I] [Fintype J] (r : Option J → ℕ)

def tier : Option (Lowering I J) → ℕ
  | none => r none
  | some (.inr j) => r (some j)
  | some (.inl (_,false)) => univ.sup r + 2
  | some (.inl (_,true)) => univ.sup r + 1

def core (I : Type) [Fintype I] (r : Option J → ℕ) := Guide.code (tier (I:=I) r)

theorem lower (i : I) : core I r (some (.inl (i,true))) < core I r (some (.inl (i,false))) := by
  by_contra! h
  have hh := Guide.code_le h
  exact (Nat.not_succ_le_self _) hh

theorem surplus (a : Option J) (i : I) (b : Bool) :
    core I r (a.map Sum.inr) < core I r (some (.inl (i,b))) := by
  by_contra! h
  have hr : tier (I:=I) r (a.map Sum.inr) = r a := by cases a <;> rfl
  have he := (Guide.code_le h).trans (hr.le.trans (le_sup (f:=r) (mem_univ a)))
  cases b <;> simp only [tier] at he <;> omega

theorem preserve (a b : Option J)
    (h : core I r (a.map Sum.inr) ≤ core I r (b.map Sum.inr)) : r a ≤ r b := by
  have hh := Guide.code_le h
  cases a <;> cases b <;> exact hh

def pos : Line k → ℕ
  | none => 0
  | some t => 2*k - t.val

theorem pos_bound (l : Line k) : pos l ≤ 2*k := by cases l <;> simp [pos]

def height (s : Option (Lowering I J) → ℕ) : Option (Remaining I J k) → ℕ
  | none => s none * (2*k+1)
  | some (j,l) => s (some j) * (2*k+1) + pos l

def order (I : Type) [Fintype I] (r : Option J → ℕ) (k : ℕ) :=
  Guide.code (height (k:=k) (core I r))

theorem order_inj (k : ℕ) : Function.Injective (order I r k) := Guide.code_inj _

def root (a : Option (Remaining I J k)) := a.map Prod.fst

theorem root_le (a b : Option (Remaining I J k))
    (h : order I r k a ≤ order I r k b) : core I r (root a) ≤ core I r (root b) := by
  have bounds (z : Option (Remaining I J k)) :
      core I r (root z) * (2*k+1) ≤ height (core I r) z ∧
      height (core I r) z < (core I r (root z)+1) * (2*k+1) := by
    rw [Nat.add_mul,one_mul]
    rcases z with _|⟨j,l⟩
    · simp [root,height]
    · simp [root,height, Nat.lt_succ_of_le (pos_bound l)]
  have he := ((bounds a).1.trans (Guide.code_le h)).trans_lt (bounds b).2
  by_contra! hh
  exact he.not_ge (Nat.mul_le_mul_right (2*k+1) hh)

theorem position_le (j : Lowering I J) (a b : Line k)
    (h : order I r k (some (j,a)) ≤ order I r k (some (j,b))) : pos a ≤ pos b := by
  have he := Guide.code_le h
  simpa [height] using he

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.lower
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.surplus
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.preserve
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.pos_bound
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.order_inj
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.root_le
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.position_le
