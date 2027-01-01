import SK1546Separate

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


open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.QuotientTerm Erdos366.MixedGate Erdos366.TapPrice
open Erdos366.RawPacket Erdos366.RemovalGate
open WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open scoped BigOperators NumberField
set_option maxHeartbeats 5400000
set_option maxRecDepth 17500

omit [IsGalois ℚ E]
open Global366.GainLink.Packet

variable (p : Plan d G) (a : Fin p.A) (c : Alphabet d)
    {v : FinPlace E} (Z : ScaledModel v 0) (h : ℝ)

theorem leafTap1546 :
    leaves267 d p a c Z h =
      Read.tap (up h) (fun _ y l k => (p.pkt a c).leaf l k y) := by
  refine Read.ext fun W x hx => ?_
  simp only [leaves267, World.sees_finset_sup, World.sees_tap, Finset.mem_univ,
    forall_true_left, hx, true_and]
  exact ⟨fun z => World.at_pi.mpr fun l => World.at_pi.mpr (z l),
    fun z l => World.at_pi.mp (World.at_pi.mp z l)⟩

theorem outTap1546 :
    (pieceTap228 d p 0 h a c).read Z =
      Read.tap (up h) (fun _ y k => (p.pkt a c).value k y) := by
  refine le_antisymm ?_ (exact266 d p a c Z h)
  rw [pieceTap228, Test.read_sum]
  refine Finset.sup_le fun k _ => ?_
  rw [Test.read_tap]
  exact (Tap.read_le_tap Z _ _).trans
    (post266 Z.series _ h (out266 d p a c) (fun x => x k))

theorem turn1546 (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)
    {e : ℝ}
    (bound : ∀ T : ScaledModel sys.v₀ 0,
      T.testPrice.cost ((p.pkt a c).taps +
        (pieceMarkers228 d p a c + pieceTap228 d p (modulus pr l) ((G:ℝ)^250) a c +
          pieceTap228 d p 0 h a c)) ≤
      T.testPrice.cost (p.pkt a c).taps +
        ((batch G:ℝ) * allLength267 d p a c * ((G:ℝ)^300 - h) +
          (batch G:ℝ) * p.out.mass * Module.finrank ℚ E *
            Real.log (modulus pr l) * ((G:ℝ)^250-h) + vectorCost267 d p a c * h + e)) :
    sys.C.cost (piece228 d p pr l h a c) ≤ sys.C.cost (tapped d p a c) +
      ((batch G:ℝ) * allLength267 d p a c * ((G:ℝ)^300 - h) +
        (batch G:ℝ) * p.out.mass * Module.finrank ℚ E *
          Real.log (modulus pr l) * ((G:ℝ)^250-h) + vectorCost267 d p a c * h + e) := by
  apply sys.C_transfer.le (.cost _) ((TestPrice.Aff.cost _).add (.const _))
  intro T
  have same : (tapped d p a c).read T = (p.pkt a c).taps.read T := by
    simp only [tapped, Test.read_add, Test.read_sum, Test.read_tap,
      Tap.read_zero, Finset.sup_bot, sup_bot_eq]
  have full : (piece228 d p pr l h a c).read T =
      ((p.pkt a c).taps + (pieceMarkers228 d p a c +
        pieceTap228 d p (modulus pr l) ((G:ℝ)^250) a c + pieceTap228 d p 0 h a c)).read T := by
    simp only [piece228,piecePrior228,Test.read_add,same,sup_assoc]
  rw [T.testPrice_congr full,T.testPrice_congr same]
  exact bound T

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.leafTap1546
#print axioms Erdos366.Skeleton.Neutral.outTap1546
#print axioms Erdos366.Skeleton.Neutral.turn1546
