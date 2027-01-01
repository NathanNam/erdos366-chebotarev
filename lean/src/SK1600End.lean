import SK1597End
import SK1592End
import SK1599End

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

variable (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (cap : ℝ)

theorem framedOffers1600 (T : Type) [Fintype T] (hi : Imaginary E) (frame : frame1492 sys) (primes : PrincipalIntervals)
    (hp : 0 < cap) :
    let D := blank1593 d T
    ∃ (K : ℝ) (p₀ : ℕ → ℕ) (Z : ScaledModel sys.v₀ 0) (C : ℝ)
      (shape : Tree L Unit) (current : ↥D.positiveMass → Labels E L),
      Erdos366.ShadowField.Control E K ∧ splitSequence E pr p₀ ∧ Represents sys Z ∧ 1 ≤ C ∧
      Tendsto (fun G => baseWidth1514 D pr p₀ G / (G:ℝ)^100) atTop (𝓝 1) ∧
      (∀ A : ℝ, ∀ᶠ G : ℕ in atTop, 3*Erdos366.MomentProof.bump (Real.log G) ≤ (G:ℝ)^(-A)) ∧
      Erdos366.SameGate.Separate shape ∧ (∀ l, occurs l shape) ∧
      Erdos366.SameGate.level shape = d.depth ∧
      (∀ {m : ℕ} (p : Plan D m), p.current = current → currentBands D p) ∧
      ∃ q : ∀ G : ℕ, Fin (G^2) → Plan D G,
      candidateUpper1529 D sys p₀ pr cap (fun G j => XZ D (q G j)) ∧
      candidateUpper1529 d sys p₀ pr cap (fun G j => XZ d (retain1595 d T (q G j))) ∧
      candidateUpper d sys p₀ pr cap (fun G j => XZ d (retain1595 d T (q G j))) ∧
      ∀ᶠ G : ℕ in atTop, ∃ (r : Run1530 D sys p₀ pr cap Z C shape current G)
        (t : List (Move1493Wide D G cap)),
        sharpRun1552 D sys p₀ pr cap Z C shape current K r ∧ t.length < G ∧
        ∀ j, q G j = (schedule1530 D sys p₀ pr cap Z C shape current r t j).p := by
  intro D
  obtain ⟨K,p₀,Z,C,shape,current,ck,seq,rep,hc,scale,drift,sep,occ,level,cur,sel⟩ :=
    onFrame1592 D sys pr cap hi frame primes hp
  obtain ⟨q,upper,run⟩ := family1597 D sys p₀ pr cap Z C shape current _ sel
  obtain ⟨wide,ordinary⟩ := upper1597 d sys p₀ pr cap T q hp upper
  exact ⟨K,p₀,Z,C,shape,current,ck,seq,rep,hc,scale,drift,sep,occ,level,cur,
    q,upper,wide,ordinary,run⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.framedOffers1600
