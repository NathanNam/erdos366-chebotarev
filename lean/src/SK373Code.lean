import SK368Convex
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
variable [Fintype I] [Fintype J]
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

variable {D : Type} (r : Option J → ℕ) (f : Option (Lowering I J) → D)

def grouped373 : Option (Lowering I J) → ℕ :=
  Guide.code (pair364 (Grade.tier r) (first368 (Grade.core I r) f))

theorem inj373 : Function.Injective (grouped373 r f) := Guide.code_inj _

theorem tiers373 {a b : Option (Lowering I J)}
    (h : grouped373 r f a ≤ grouped373 r f b) :
    Grade.tier r a ≤ Grade.tier r b := by
  rcases pairLE364 (Grade.tier r) (first368 (Grade.core I r) f) (Guide.code_le h) with hh|hh
  · exact hh.le
  · exact hh.1.le

theorem earlier373 {a b : Option (Lowering I J)}
    (h : Grade.tier r a < Grade.tier r b) : grouped373 r f a < grouped373 r f b :=
  lt_of_not_ge fun hba => h.not_ge (tiers373 r f hba)

theorem compact373 (hr : Function.Injective r) (a b : Option J)
    (h : grouped373 r f (a.map Sum.inr) < grouped373 r f (b.map Sum.inr)) : r a < r b := by
  have hh := tiers373 r f h.le
  have he : r a ≤ r b := by cases a <;> cases b <;> exact hh
  apply he.lt_of_ne
  intro h₀
  exact h.ne (congrArg (fun z : Option J => grouped373 r f (z.map Sum.inr)) (hr h₀))

theorem feeds373 (a : Option J) (i : I) (y : Bool) :
    grouped373 r f (a.map Sum.inr) < grouped373 r f (some (.inl (i,y))) := by
  apply earlier373
  have he : Grade.tier (I:=I) r (a.map Sum.inr) = r a := by cases a <;> rfl
  rw [he]
  have ha : r a ≤ univ.sup r := le_sup (f:=r) (mem_univ a)
  cases y <;> simp only [Grade.tier] <;> omega

theorem pair373 (i : I) :
    grouped373 r f (some (.inl (i,true))) < grouped373 r f (some (.inl (i,false))) := by
  apply earlier373
  simp only [Grade.tier]
  omega


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.grouped373
#print axioms Erdos366.Skeleton.Neutral.inj373
#print axioms Erdos366.Skeleton.Neutral.tiers373
#print axioms Erdos366.Skeleton.Neutral.earlier373
#print axioms Erdos366.Skeleton.Neutral.compact373
#print axioms Erdos366.Skeleton.Neutral.feeds373
#print axioms Erdos366.Skeleton.Neutral.pair373
