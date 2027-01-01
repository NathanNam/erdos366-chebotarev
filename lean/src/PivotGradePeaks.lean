import PivotGradeCentral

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

variable [Fintype I] [Fintype J] (r : Option J → ℕ)

def Peak (r : Option J → ℕ) (U : Submodule K (Coord n (Remaining I J k) → K))
    (d : Lowering I J) : Prop :=
  ∃ z ∈ U, (∀ l, z (.inr (d,l)) = LiftChain.chain 1 l) ∧
    ∀ a, core I r (some d) < core I r (root (block a)) → z a = 0

theorem peak_feed (i : I) (y : Bool) (hy : v ≤ q (feedIx i y)) :
    Peak r (level K (LiftChain.expand k B) q v) (.inl (i,y)) := by
  refine ⟨_,active v (LiftChain.expand k B) _ hy,?_,?_⟩
  · intro l
    simp [LiftChain.expand,feedIx,LiftChain.feed]
  · rintro (a|⟨d,l⟩) ht
    · rfl
    · have hd : d ≠ Sum.inl (i,y) := by rintro rfl; exact lt_irrefl _ ht
      cases l <;> simp [LiftChain.expand,feedIx,LiftChain.feed,LiftChain.chain,hd]

theorem peak_missing (i : I) (hi : missing q b v i) :
    Peak r (level K (LiftChain.expand k B) q v) (.inl (i,lost q v i)) := by
  let z := LiftChain.expand k B (seedIx i)
  have hz : z ∈ level K (LiftChain.expand k B) q v := active _ _ _ hi.1
  by_cases he : v ≤ q (feedIx i false)
  · rw [lost,decide_eq_true he]
    refine ⟨_, sub_mem (neg_mem hz) (active v (LiftChain.expand k B) _ he),?_,?_⟩
    · intro l
      cases l <;> simp [z,LiftChain.expand,LiftChain.seed,seedIx,feedIx,LiftChain.feed,LiftChain.chain]
    · rintro (a|⟨⟨d,y⟩|j,l⟩) ht
      · exact False.elim ((surplus r none i true).not_ge ht.le)
      · by_cases hd : d = i
        · subst d
          cases y
          · cases l <;> simp [z,LiftChain.expand,LiftChain.seed,seedIx,feedIx,LiftChain.feed,LiftChain.chain]
          · exact False.elim (lt_irrefl _ ht)
        · cases l <;> simp [z,LiftChain.expand,LiftChain.seed,seedIx,feedIx,LiftChain.feed,LiftChain.chain,hd]
      · exact False.elim ((surplus r (some j) i true).not_ge ht.le)
  · rw [lost,decide_eq_false he]
    refine ⟨_,neg_mem hz,?_,?_⟩
    · intro l
      cases l <;> simp [z,LiftChain.expand,LiftChain.seed,seedIx,LiftChain.chain]
    · rintro (a|⟨⟨d,y⟩|j,l⟩) ht
      · exact False.elim ((surplus r none i false).not_ge ht.le)
      · have hd : d ≠ i := by
          rintro rfl
          cases y
          · exact lt_irrefl _ ht
          · exact (lower r d).not_ge ht.le
        cases l <;> simp [z,LiftChain.expand,LiftChain.seed,seedIx,LiftChain.chain,hd]
      · exact False.elim ((surplus r (some j) i false).not_ge ht.le)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.peak_feed
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.peak_missing
