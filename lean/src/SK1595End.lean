import SK1595Columns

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


open Global366.GainLink.Packet
open Erdos366.QuotientTerm
omit [IsGalois ℚ E]
variable (T : Type) [Fintype T]
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable (p : Plan (blank1593 d T) G)

def retain1595 : Plan d G where
  A := p.A
  many := p.many
  out := p.out
  tag := p.tag
  pkt a c := p.pkt a (letters1595 d T c)
  mix := p.mix
  unimodular := p.unimodular
  width := p.width
  reserveWidth a c := p.reserveWidth a (first1595 d T c)
  floor := p.floor
  κ₀ := p.κ₀
  pos := p.pos
  current := p.current
  old := p.old

theorem now1595 (a : Alphabet d) :
    now (blank1593 d T) p (letters1595 d T a) = now d (retain1595 d T p) a := by
  rcases a with (j|z)|w <;> rfl

theorem restrict1595 {C : Type} [Fintype C] (j : C → Alphabet d) :
    restrictTo (blank1593 d T) p (letters1595 d T ∘ j) =
      restrictTo d (retain1595 d T p) j := by
  unfold restrictTo
  simp only [Function.comp_apply, now1595 d T p]
  rfl

theorem retained1595 : restrictTo (blank1593 d T) p (letters1595 d T) = XZ d (retain1595 d T p) := by
  exact restrict1595 d T p id

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.retain1595
#print axioms Erdos366.Skeleton.Neutral.now1595
#print axioms Erdos366.Skeleton.Neutral.restrict1595
#print axioms Erdos366.Skeleton.Neutral.retained1595
