import SK361End
import SK360End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Finset Interlace Station Submodule
open Census.Pivot Grade
variable {K I J : Type} [Field K] {k v : ℕ}

set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

variable {q : Incoming I J k → ℕ} {b : I → ℕ} (B : I → Coord n J → K)
def peak371 (ρ : Option (Lowering I J) → ℕ) (U : Submodule K (Coord n (Remaining I J k) → K))
    (d : Lowering I J) : Prop :=
  ∃ z ∈ U, (∀ l, z (.inr (d,l)) = LiftChain.chain 1 l) ∧
    ∀ a, ρ (some d) < ρ (root (block a)) → z a = 0

variable (ρ : Option (Lowering I J) → ℕ)

theorem feed371 (i : I) (y : Bool) (hy : v ≤ q (feedIx i y)) :
    peak371 ρ (level K (LiftChain.expand k B) q v) (.inl (i,y)) := by
  refine ⟨_,active v (LiftChain.expand k B) _ hy,?_,?_⟩
  · intro l
    simp [LiftChain.expand,feedIx,LiftChain.feed]
  · rintro (a|⟨d,l⟩) ht
    · rfl
    · have hd : d ≠ Sum.inl (i,y) := by rintro rfl; exact lt_irrefl _ ht
      cases l <;> simp [LiftChain.expand,feedIx,LiftChain.feed,LiftChain.chain,hd]

theorem missing371
    (hbelow : ∀ (a : Option J) i y, ρ (a.map Sum.inr) < ρ (some (.inl (i,y))))
    (hpair : ∀ i, ρ (some (.inl (i,true))) < ρ (some (.inl (i,false))))
    (i : I) (hi : missing q b v i) :
    peak371 ρ (level K (LiftChain.expand k B) q v) (.inl (i,lost q v i)) := by
  let z := LiftChain.expand k B (seedIx i)
  have hz : z ∈ level K (LiftChain.expand k B) q v := active _ _ _ hi.1
  by_cases he : v ≤ q (feedIx i false)
  · rw [lost,decide_eq_true he]
    refine ⟨_, sub_mem (neg_mem hz) (active v (LiftChain.expand k B) _ he),?_,?_⟩
    · intro l
      cases l <;> simp [z,LiftChain.expand,LiftChain.seed,seedIx,feedIx,LiftChain.feed,LiftChain.chain]
    · rintro (a|⟨⟨d,y⟩|j,l⟩) ht
      · exact False.elim ((hbelow none i true).not_ge ht.le)
      · by_cases hd : d = i
        · subst d
          cases y
          · cases l <;> simp [z,LiftChain.expand,LiftChain.seed,seedIx,feedIx,LiftChain.feed,LiftChain.chain]
          · exact False.elim (lt_irrefl _ ht)
        · cases l <;> simp [z,LiftChain.expand,LiftChain.seed,seedIx,feedIx,LiftChain.feed,LiftChain.chain,hd]
      · exact False.elim ((hbelow (some j) i true).not_ge ht.le)
  · rw [lost,decide_eq_false he]
    refine ⟨_,neg_mem hz,?_,?_⟩
    · intro l
      cases l <;> simp [z,LiftChain.expand,LiftChain.seed,seedIx,LiftChain.chain]
    · rintro (a|⟨⟨d,y⟩|j,l⟩) ht
      · exact False.elim ((hbelow none i false).not_ge ht.le)
      · have hd : d ≠ i := by
          rintro rfl
          cases y
          · exact lt_irrefl _ ht
          · exact (hpair d).not_ge ht.le
        cases l <;> simp [z,LiftChain.expand,LiftChain.seed,seedIx,LiftChain.chain,hd]
      · exact False.elim ((hbelow (some j) i false).not_ge ht.le)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.peak371
#print axioms Erdos366.Skeleton.Neutral.feed371
#print axioms Erdos366.Skeleton.Neutral.missing371
