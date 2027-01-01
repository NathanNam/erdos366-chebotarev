import SK1586End
import SK1552End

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

def spectral719 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
    {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
    (d : Presentation x y P S L n)
    (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L) (K : ℝ),
    splitSequence E pr p₀ → Represents sys Z → 1 ≤ C → 0 < cap →
    Tendsto (fun G => baseWidth1514 d pr p₀ G / (G:ℝ)^100) atTop (𝓝 1) →
    (∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) →
    (∀ᶠ G : ℕ in atTop, ∃ r : Run1530 d sys p₀ pr cap Z C shape current G,
      sharpRun1552 d sys p₀ pr cap Z C shape current K r) →
    selection1531 d sys p₀ pr cap Z C shape current

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.spectral719
