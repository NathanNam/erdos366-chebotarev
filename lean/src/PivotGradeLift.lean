import PivotGradePeaks

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
open GainLink.Packet GainLink NumberField Finset Interlace Station Submodule Chain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
variable {K I J : Type} [Field K] {k n v : ℕ}

open Census.Pivot
variable {q : Incoming I J k → ℕ} {b : I → ℕ} {a : Coord n J → ℕ}
  {o : Coord n (Remaining I J k) → ℕ} (D : Cut q b a o v)
  (B : I → Coord n J → K)

variable [Fintype I] [Fintype J] [NumberField K] {x y c d : K} {g : Aut K} {r : Option J → ℕ}

theorem later (hr : Function.Injective r) (a b : Option J)
    (h : core I r (a.map Sum.inr) < core I r (b.map Sum.inr)) : r a < r b := by
  refine (preserve r _ _ h.le).lt_of_ne ?_
  intro he
  rw [hr he] at h
  exact lt_irrefl _ h

variable (hv : 0 < v) (hr : Function.Injective r)
  (h : Adapted (priorities n r) B b (monomials J n x y c d g).row a)

omit [Fintype I] [Fintype J] in
include hv h in
theorem compact_row (i : Coord n J) (hi : v ≤ a i) :
    Head (priorities n r) (level K B b v) i ((monomials J n x y c d g).row i) := by
  have hx : (monomials J n x y c d g).row i ∈
      Graded (priorities n r) (level K B b v) (priorities n r i) := by
    rw [h v hv]
    exact subset_span ⟨i,hi,rfl,rfl⟩
  obtain ⟨w,⟨hw,hp⟩,he⟩ := hx
  exact ⟨w,hw,hp,he⟩

include hv D h hr in
theorem peak_displaced (j : J) (hj : v ≤ a (.inr j)) :
    Peak r (level K (LiftChain.expand k B) q v) (.inr j) := by
  obtain ⟨w,hw,hp,he⟩ := compact_row B hv h _ hj
  have hj' : w (.inr j) = 1 := by
    simpa [piece_apply,Matrix.row,monomials] using congrFun he (.inr j)
  refine ⟨_,widen_mem D B w hw,?_,?_⟩
  · intro l
    exact congrArg (fun x => LiftChain.chain x l) hj'
  · rintro (i|⟨z|a,l⟩) ht
    · exact hp (.inl i) (later hr (some j) none ht)
    · rfl
    · have hl := hp (.inr a) (later hr (some j) (some a) ht)
      cases l <;> simp [widen,LiftChain.chain,hl]

include hv D h hr in
theorem symmetric (i : Fin (n+1)) (hi : v ≤ a (.inl i)) :
    Head (priorities n (order I r k)) (level K (LiftChain.expand k B) q v) (.inl i)
      ((monomials (Remaining I J k) n x y c d g).row (.inl i)) := by
  obtain ⟨w,hw,hp,he⟩ := compact_row B hv h _ hi
  refine ⟨_,widen_mem D B w hw,?_,?_⟩
  · rintro (j|⟨z|a,l⟩) ht
    · exact False.elim (Nat.not_succ_le_self _ ht)
    · rfl
    · have hl : order I r k none < order I r k (some (.inr a,l)) := ht
      have hn : core I r none ≠ core I r (some (.inr a)) := by
        intro ha
        have hi' := Guide.code_inj (tier (I:=I) r) ha
        cases hi'
      have hb := (root_le r _ _ hl.le).lt_of_ne hn
      have hu := hp (.inr a) (later hr none (some a) hb)
      cases l <;> simp [widen,LiftChain.chain,hu]
  · funext j
    rcases j with j|s
    · have hj : w (.inl j) = (monomials J n x y c d g).row (.inl i) (.inl j) := by
        simpa [piece_apply,priorities,block] using congrFun he (.inl j)
      rw [piece_apply,ite_eq_left (by rfl)]
      exact hj
    · have hj : order I r k (some s) ≠ order I r k none :=
        fun h' => by cases order_inj r k h'
      rw [piece_apply]
      split
      · next hEq => exact False.elim (hj hEq)
      · rfl

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.later
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.compact_row
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.peak_displaced
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.symmetric
