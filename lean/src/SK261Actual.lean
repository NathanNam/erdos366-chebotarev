import SK260End
import OAI.NumberTheory.Beal.WindowPrice.Solo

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

/-- On one actual batch coordinate, ask both full-cut markers on the
same page. The leaf is fixed for both outputs. The enlarged bands use
the respective labels, so no equality of their endpoints is needed. -/
def solo261 (z w : L × Gal(E/ℚ) × Band) (k : Fin (batch G))
    (tap : TapList (p.pkt a (.inl (.inl i))).Ω) (top : Fin 2 → ℝ) :
    Mux E (p.pkt a (.inl (.inl i))).env Unit (Fin 2) 1 :=
  let t := p.pkt a (.inl (.inl i))
  let sensor : Gal(E/ℚ) → Win E t.env := fun g =>
    let f := RingOfIntegers.mapRingHom g.toRingHom
    Win.marker (p.tag l) (fun r => f (t.leaf l k r))
      (fun _ _ he => congrArg f (t.ht l k he))
  Mux.solo tap ![sensor z.2.1,sensor w.2.1]
    ![expanded d z.1 z.2.2 p.κ₀ p.pos G,expanded d w.1 w.2.2 p.κ₀ p.pos G] top

variable (z w : L × Gal(E/ℚ) × Band) (k : Fin (batch G))
    (tap : TapList (p.pkt a (.inl (.inl i))).Ω) (top : Fin 2 → ℝ)

theorem first261 (r : (p.pkt a (.inl (.inl i))).Ω) :
    (((solo261 d p a i l z w k tap top).win 0).x r : E) =
      z.2.1 (sample244 d p a i l k r) := rfl

theorem second261 (r : (p.pkt a (.inl (.inl i))).Ω) :
    (((solo261 d p a i l z w k tap top).win 1).x r : E) =
      w.2.1 (sample244 d p a i l k r) := rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.solo261
#print axioms Erdos366.Skeleton.Neutral.first261
#print axioms Erdos366.Skeleton.Neutral.second261
