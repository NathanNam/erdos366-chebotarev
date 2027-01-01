import SK373Code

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
variable [Fintype I] [Fintype J]
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

variable {D : Type} (r : Option J → ℕ) (f : Option (Lowering I J) → D)

theorem tied373 {a b : Option (Lowering I J)}
    (ht : Grade.tier r a = Grade.tier r b)
    (h : grouped373 r f a ≤ grouped373 r f b) :
    first368 (Grade.core I r) f a ≤ first368 (Grade.core I r) f b := by
  rcases pairLE364 (Grade.tier r) (first368 (Grade.core I r) f) (Guide.code_le h) with hh|hh
  · exact (hh.ne ht).elim
  · exact hh.2

theorem segment373 (a b d : Option (Lowering I J))
    (ht : Grade.tier r a = Grade.tier r d)
    (hab : grouped373 r f a ≤ grouped373 r f b)
    (hbd : grouped373 r f b ≤ grouped373 r f d) (he : f a = f d) :
    f a = f b := by
  have ht' := le_antisymm (tiers373 r f hab) ((tiers373 r f hbd).trans_eq ht.symm)
  have hi : Function.Injective (Grade.core I r) := Guide.code_inj _
  have hd := (fibres368 _ f hi a d).mpr he
  exact (fibres368 _ f hi a b).mp (le_antisymm (tied373 r f ht' hab)
    ((tied373 r f (ht'.symm.trans ht) hbd).trans_eq hd.symm))

theorem existsRank373 (hr : Function.Injective r) :
    ∃ ρ : Option (Lowering I J) → ℕ, Function.Injective ρ ∧
      (∀ a b : Option J, ρ (a.map Sum.inr) < ρ (b.map Sum.inr) → r a < r b) ∧
      (∀ (a : Option J) i y, ρ (a.map Sum.inr) < ρ (some (.inl (i,y)))) ∧
      (∀ i, ρ (some (.inl (i,true))) < ρ (some (.inl (i,false)))) ∧
      ∀ i j : I, ∀ s : Bool, ∀ b,
        ρ (some (.inl (i,s))) ≤ ρ b → ρ b ≤ ρ (some (.inl (j,s))) →
        f (some (.inl (i,s))) = f (some (.inl (j,s))) →
        f (some (.inl (i,s))) = f b := by
  refine ⟨grouped373 r f,inj373 r f,compact373 r f hr,feeds373 r f,pair373 r f,?_⟩
  intro i j s b
  exact segment373 r f _ b _ (by cases s <;> rfl)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tied373
#print axioms Erdos366.Skeleton.Neutral.segment373
#print axioms Erdos366.Skeleton.Neutral.existsRank373
