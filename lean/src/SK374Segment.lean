import SK373End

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

omit [Fintype I] [Fintype J] in
theorem split374 (a : Option (Lowering I J)) :
    (∃ x : Option J, a = x.map Sum.inr) ∨ ∃ i y, a = some (.inl (i,y)) := by
  rcases a with _|⟨i,y⟩|j
  · exact Or.inl ⟨none,rfl⟩
  · exact Or.inr ⟨i,y,rfl⟩
  · exact Or.inl ⟨some j,rfl⟩

theorem segment374
    (h0 : ∀ (x : Option J) i y, f (x.map Sum.inr) ≠ f (some (.inl (i,y))))
    (hs : ∀ i j y z, f (some (.inl (i,y))) = f (some (.inl (j,z))) → y = z)
    (h : ∀ x y z : Option J, r x ≤ r y → r y ≤ r z →
      f (x.map Sum.inr) = f (z.map Sum.inr) → f (x.map Sum.inr) = f (y.map Sum.inr))
    (a b d : Option (Lowering I J)) (hab : grouped373 r f a ≤ grouped373 r f b)
    (hbd : grouped373 r f b ≤ grouped373 r f d) (he : f a = f d) :
    f a = f b := by
  rcases split374 a with ⟨x,rfl⟩|⟨i,w,rfl⟩
  · rcases split374 d with ⟨z,rfl⟩|⟨j,s,rfl⟩
    · rcases split374 b with ⟨y,rfl⟩|⟨m,t,rfl⟩
      · have hm (u v : Option J)
            (hu : grouped373 r f (u.map Sum.inr) ≤ grouped373 r f (v.map Sum.inr)) :
            r u ≤ r v := by
          have h₁ := tiers373 r f hu
          cases u <;> cases v <;> exact h₁
        exact h x y z (hm x y hab) (hm y z hbd) he
      · exact ((feeds373 r f z m t).not_ge hbd).elim
    · exact (h0 x j s he).elim
  · rcases split374 d with ⟨z,rfl⟩|⟨j,s,rfl⟩
    · exact (h0 z i w he.symm).elim
    · have hw := hs i j w s he
      subst s
      exact segment373 r f _ b _ (by cases w <;> rfl) hab hbd he


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.split374
#print axioms Erdos366.Skeleton.Neutral.segment374
