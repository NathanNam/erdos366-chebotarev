import SK1590Law
import SK1589End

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

theorem proof719 : spectral719 := by
  intro E _ _ _ x y P S L _ _ _ n d sys p₀ pr cap Z C shape current K hp rep hc hcap scale cur supply
  refine sweepOnly1586 d sys p₀ pr cap Z C shape current hp rep hc hcap scale ?_
  filter_upwards [supply, terminalSweep1589 d sys p₀ pr cap Z C shape current hp K hc cur]
    with G run cost
  obtain ⟨r,hr⟩ := run
  exact ⟨r,cost r hr⟩

variable (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (cap : ℝ)

theorem onFrame1590 (hi : Imaginary E) (frame : frame1492 sys) (primes : PrincipalIntervals)
    (hp : 0 < cap) :
    ∃ (p₀ : ℕ → ℕ) (Z : ScaledModel sys.v₀ 0) (C : ℝ)
      (shape : Tree L Unit) (current : ↥d.positiveMass → Labels E L),
      splitSequence E pr p₀ ∧ Represents sys Z ∧ 1 ≤ C ∧
      Tendsto (fun G => baseWidth1514 d pr p₀ G / (G:ℝ)^100) atTop (𝓝 1) ∧
      (∀ A : ℝ, ∀ᶠ G : ℕ in atTop, 3*Erdos366.MomentProof.bump (Real.log G) ≤ (G:ℝ)^(-A)) ∧
      Erdos366.SameGate.Separate shape ∧ (∀ l, occurs l shape) ∧
      Erdos366.SameGate.level shape = d.depth ∧
      (∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) ∧
      selection1531 d sys p₀ pr cap Z C shape current := by
  obtain ⟨K,ck⟩ := Erdos366.ShadowField.control E
  obtain ⟨p₀,Z,C,shape,current,seq,rep,hc,scale,drift,sep,occ,level,cur,all⟩ :=
    runs1552 d sys pr cap ck hi frame primes hp
  exact ⟨p₀,Z,C,shape,current,seq,rep,hc,scale,drift,sep,occ,level,cur,
    proof719 E d sys p₀ pr cap Z C shape current K seq rep hc hp scale cur all⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.proof719
#print axioms Erdos366.Skeleton.Neutral.onFrame1590
