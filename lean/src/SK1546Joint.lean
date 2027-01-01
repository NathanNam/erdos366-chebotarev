import SK1546Cell
import SK1546Envelope
import SK1546Reads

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

open Erdos366.RingGate Erdos366.PacketFamily Erdos366.ShadowField Erdos366.SourceCost
open Erdos366.MarkerFee Erdos366.ShadowGate
variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
    (b : Cell1504 G δ tag I t)
    {v : FinPlace E} (Z : ScaledModel v 0)

theorem joint1546 {J : Sector} {tag' : L → Sector}
    (a : Erdos366.Skeleton.Calibration.Piece E L G J tag')
    (ho : J = rootSector t) (ht : tag' = tag) (ha : HEq a (piece1505 b))
    (ord : Ordered I t) (lab : labels tag t) (h : ℝ) (hh : 0 ≤ h) (top : h ≤ marker G)
    (M P V : Test E a.env) {m p f : ℝ}
    (hM : (M.read Z).UB (Read.tap (up h) (fun _ y l k => a.leaf l k y)) (Asymptotic.const Z.U m))
    (hP : (P.read Z).UB (V.read Z) (Asymptotic.const Z.U p))
    (hF : (Read.tap (up h) (fun _ y l k => a.leaf l k y) : Read Z.series (fun _ => a.env)).UB
      ⊥ (Asymptotic.const Z.U f))
    (hV : V.read Z = Read.tap (up h) (fun _ y k => a.value k y)) :
    Z.testPrice.cost (a.taps + (M + P + V)) ≤
      Z.testPrice.cost a.taps + (m + p + f + phase1503 E t G) := by
  subst J tag'
  have ha' := eq_of_heq ha
  subst a
  refine envelope1546 Z (pieceCode1505 b) M P V _ hM hP hF ?_
  rw [hV]
  exact evalWarm1546 b Z ord lab h hh top

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.joint1546
