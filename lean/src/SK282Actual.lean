import SK261End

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


open WindowPrice
variable (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass) (l : L)
omit [IsGalois ℚ E]

/-- Ask both full-cut markers at all batch coordinates in one test.
There is one assignment and one page, and each top may vary. -/
def solo282 (z w : L × Gal(E/ℚ) × Band)
    (tap : TapList (p.pkt a (.inl (.inl i))).Ω) (top : Fin 2 × Fin (batch G) → ℝ) :
    Mux E (p.pkt a (.inl (.inl i))).env Unit (Fin 2 × Fin (batch G)) 1 :=
  let t := p.pkt a (.inl (.inl i))
  let sensor (k : Fin (batch G)) : Gal(E/ℚ) → Win E t.env := fun g =>
    let f := RingOfIntegers.mapRingHom g.toRingHom
    Win.marker (p.tag l) (fun r => f (t.leaf l k r))
      (fun _ _ he => congrArg f (t.ht l k he))
  Mux.solo tap (fun j => ![sensor j.2 z.2.1,sensor j.2 w.2.1] j.1)
    (fun j => ![expanded d z.1 z.2.2 p.κ₀ p.pos G,expanded d w.1 w.2.2 p.κ₀ p.pos G] j.1) top

variable (z w : L × Gal(E/ℚ) × Band) (k : Fin (batch G))
    (tap : TapList (p.pkt a (.inl (.inl i))).Ω) (top : Fin 2 × Fin (batch G) → ℝ)

theorem first282 (r : (p.pkt a (.inl (.inl i))).Ω) :
    (((solo282 d p a i l z w tap top).win (0,k)).x r : E) =
      z.2.1 (sample244 d p a i l k r) := rfl

theorem second282 (r : (p.pkt a (.inl (.inl i))).Ω) :
    (((solo282 d p a i l z w tap top).win (1,k)).x r : E) =
      w.2.1 (sample244 d p a i l k r) := rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.solo282
#print axioms Erdos366.Skeleton.Neutral.first282
#print axioms Erdos366.Skeleton.Neutral.second282
