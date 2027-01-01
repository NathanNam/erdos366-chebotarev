import SK372Move
import SK371End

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
open Census.Pivot Grade Chain
variable {K I J : Type} [Field K] {k v : ℕ}
variable [Fintype I] [Fintype J]
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

variable {q : Incoming I J k → ℕ} {b : I → ℕ} {a : Coord n J → ℕ}
  {o : Coord n (Remaining I J k) → ℕ} (D : Cut q b a o v)
  {B : I → Coord n J → K}
variable [NumberField K] {x y c d : K} {g : Aut K} {r : Option J → ℕ}
  (ρ : Option (Lowering I J) → ℕ)
  (hρ : Function.Injective ρ)
  (hc : ∀ i j : Option J, ρ (i.map Sum.inr) < ρ (j.map Sum.inr) → r i < r j)

include hρ hc in
theorem every372 (hd : x*d-y*c=1) (hbelow : ∀ (a : Option J) i y, ρ (a.map Sum.inr) < ρ (some (.inl (i,y))))
    (hpair : ∀ i, ρ (some (.inl (i,true))) < ρ (some (.inl (i,false))))
    (h : Adapted (priorities n r) B b (monomials J n x y c d g).row a)
    (hcard : ∀ v, 0 < v → Fintype.card (Active q v) = Fintype.card (Active o v))
    (hcut : ∀ v, 0 < v → Nonempty (Cut q b a o v)) :
    (∀ v, 0 < v → LinearIndependent K (atLevel q (LiftChain.expand k B) v)) ∧
      Adapted (priorities n (flex371 k ρ)) (LiftChain.expand k B) q
        (monomials (Remaining I J k) n x y c d g).row o := by
  have rows (v : ℕ) (hv : 0 < v) :
      ∀ i, v ≤ o i → Head (priorities n (flex371 k ρ)) (level K (LiftChain.expand k B) q v) i
        ((monomials (Remaining I J k) n x y c d g).row i) := by
    obtain ⟨D⟩ := hcut v hv
    rintro (i|⟨m,l⟩) hi
    · exact sym372 D B ρ hρ hc hv h i ((D.symm i).mp hi)
    rcases (D.outputs m l).mp hi with ⟨t,ht,rfl⟩ | ⟨hs,rfl⟩
    · exact fresh371 B ρ m t ht
    apply extra371 D B ρ hρ m
    rcases m with ⟨i,y⟩|j
    · rcases hs with hy | ⟨hz,rfl⟩
      · exact feed371 B ρ i y hy
      · exact missing371 B ρ hbelow hpair i hz
    · exact moved372 D B ρ hc hv h j hs
  have all (v : ℕ) (hv : 0 < v) :=
    complete (mono_independent _ n hd g) (hcard v hv) (rows v hv)
  exact ⟨fun v hv => (all v hv).1,fun v hv => (all v hv).2⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.every372
