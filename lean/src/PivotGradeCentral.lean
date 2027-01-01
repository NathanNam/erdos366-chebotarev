import PivotGradeRank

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

def widen (I : Type) (k : ℕ) : (Coord n J → K) →ₗ[K] (Coord n (Remaining I J k) → K) where
  toFun w := fun
    | .inl i => w (.inl i)
    | .inr (.inl _, _) => 0
    | .inr (.inr j, l) => LiftChain.chain (w (.inr j)) l
  map_add' := by
    intro x y
    funext i
    rcases i with i|⟨a|j,_|t⟩ <;> simp [LiftChain.chain,add_comm]
  map_smul' := by
    intro c x
    funext i
    rcases i with i|⟨a|j,_|t⟩ <;> simp [LiftChain.chain]

theorem widen_seed (i : I) (k : ℕ) :
    widen I k (B i) =
      LiftChain.expand k B (seedIx i) + LiftChain.expand k B (feedIx i false) +
        LiftChain.expand k B (feedIx i true) := by
  funext a
  rcases a with a|⟨⟨z,r⟩|j,l⟩
  · simp [widen,LiftChain.expand,LiftChain.seed,LiftChain.feed,seedIx,feedIx]
  · cases r <;> cases l <;> by_cases he : z = i <;>
      simp [widen,LiftChain.expand,LiftChain.seed,LiftChain.feed,LiftChain.chain,seedIx,feedIx,he]
  · cases l <;> simp [widen,LiftChain.expand,LiftChain.seed,LiftChain.feed,LiftChain.chain,seedIx,feedIx]

theorem active {q' : I → ℕ} (v : ℕ) (B' : I → J → K) (i : I) (hi : v ≤ q' i) :
    B' i ∈ level K B' q' v := subset_span ⟨⟨i,hi⟩,rfl⟩

include D in
theorem widen_mem (w : Coord n J → K) (hw : w ∈ level K B b v) :
    widen I k w ∈ level K (LiftChain.expand k B) q v := by
  have he : level K B b v ≤ (level K (LiftChain.expand k B) q v).comap (widen I k) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change widen I k (B i.val) ∈ level K (LiftChain.expand k B) q v
    have hi := (D.complete i.val).mp i.property
    rw [widen_seed]
    exact add_mem (add_mem (active _ _ _ hi.1) (active _ _ _ (hi.2 false))) (active _ _ _ (hi.2 true))
  exact he hw

theorem expand_fresh (d : Lowering I J) (t : Fin (2*k)) :
    LiftChain.expand k B (freshIx d t) = LiftChain.fresh d t := by
  rcases d with ⟨i,r⟩|j <;> rfl

theorem fresh_mem (d : Lowering I J) (t : Fin (2*k)) (h : live q v d t) :
    LiftChain.fresh d t ∈ level K (LiftChain.expand k B) q v := by
  rw [← expand_fresh B]
  exact active _ _ _ h

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.widen_seed
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.active
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.widen_mem
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.expand_fresh
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Grade.fresh_mem
