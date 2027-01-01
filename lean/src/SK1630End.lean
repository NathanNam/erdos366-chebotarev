import SK1630Walk
import SK1553Packets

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


open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
set_option maxHeartbeats 7200000
set_option maxRecDepth 13500


open Erdos366.RunFactors Erdos366.QuotientTerm Erdos366.CascadeGate Erdos366.TwoCuts
open Erdos366.BaseChange Erdos366.PacketCosts Erdos366.DigitPrice
open Erdos366.RawPacket Erdos366.ShadowGate Erdos366.UniformStep
open Module Erdos366.LinearGate
open scoped NumberField

open Erdos366.RingGate Erdos366.MomentProof Erdos366.ShadowAngles
open Erdos366.Skeleton.Prime

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

omit [IsGalois ℚ E] in
theorem packetError1630 (hp : splitSequence E pr p₀) (rep : Represents sys Z) (hc : 1 ≤ C) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide d G cap)), t.length < G → ∀ j : Fin (G^2),
      let p := (schedule1530 d sys p₀ pr cap Z C shape current r t j).p
      ∀ l : ℕ, l ≤ 2*G^40 → ∀ z ∈ Set.Icc 0 ((G:ℝ)^250),
      ∀ (a : Fin p.A) (c : Alphabet d),
        |pieceNet228 d p sys pr l z a c -
          z * chargeWidth228 d p pr l (reserveDepth d p₀ G) a c| ≤ 6 := by
  filter_upwards [walkLower1630 d sys p₀ pr cap Z C shape current hp rep hc,
    terminalPackets1553 d sys p₀ pr cap Z C shape current,eventually_ge_atTop 2]
    with G low top hg r t ht j p l hl z hz a c
  have err := error1630 (G:ℝ) t.length (by exact_mod_cast hg)
    (by exact_mod_cast Nat.succ_le_of_lt ht)
  have h₁ := low r t ht j l hl z hz a c
  have h₂ : pieceNet228 d p sys pr l z a c ≤
      z * chargeWidth228 d p pr l (reserveDepth d p₀ G) a c + 2 :=
    top r t ht j a c l z hz
  rw [abs_le]
  constructor
  · exact (show ∀ a b c : ℝ, b-c ≤ a → c ≤ 6 → -6 ≤ a-b by intros;linarith) _ _ _ h₁ err
  · linarith only [h₂]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.packetError1630
