import SK162Marker
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Beal.SpectralBound OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Cone
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

variable (a : Plan d G) (p : Nat.Primes) (v : PPlace E p.val)

/-- Net amount per old occurrence and batch coordinate in a given column.
The cut mass is included, the divisor for the full test is not. -/
def markerRebate (j : Current d) (w : L × Gal(E/ℚ) × Band) : ℝ :=
  (a.tag w.1).mass * ((∑ z ∈ (now d a (onX d j)).filter (fun z => z.1 = w.1),
     oldPairAt a.κ₀ (w.2.1 * z.2.1⁻¹) z.2.2 w.2.2 p v) / share d w.1)

def markerBill (s : ℝ) (hs : 0 < s) (z : L × Gal(E/ℚ) × Band) : ℝ :=
  logSize (expanded d z.1 z.2.2 s hs G) * (a.tag z.1).mass * markerTop d p

def markerTotal : ℝ :=
  ∑ α : Fin a.A, ∑ j : Current d,
    ((∑ z ∈ now d a (onX d j), ∑ _k : Fin (batch G), markerBill d a p a.κ₀ a.pos z) +
     (∑ w ∈ a.old α, ∑ _k : Fin (batch G), (markerBill d a p 1 one_pos w - markerRebate d a p v j w)))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.markerRebate
#print axioms Erdos366.Skeleton.Neutral.markerBill
#print axioms Erdos366.Skeleton.Neutral.markerTotal
