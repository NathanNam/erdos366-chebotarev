import SK1745End
import SK1496Assembly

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

variable (pr : Finset Nat.Primes) (cap : ℝ)

local notation "Y₀" => Extra (Padded d)

theorem tests1746 (hi : Imaginary E) (primes : PrincipalIntervals)
    (hp : 0 < cap) :
    let D := blank1593 d Y₀
    ∃ sys : WindowPrice.System E, frame1492 sys ∧
    ∃ (K : ℝ) (p₀ : ℕ → ℕ) (Z : ScaledModel sys.v₀ 0) (C : ℝ)
      (shape : Tree L Unit) (current : ↥D.positiveMass → Labels E L),
      Erdos366.ShadowField.Control E K ∧ splitSequence E pr p₀ ∧ Represents sys Z ∧ 1 ≤ C ∧
      Tendsto (fun G => baseWidth1514 D pr p₀ G / (G:ℝ)^100) atTop (𝓝 1) ∧
      (∀ A : ℝ, ∀ᶠ G : ℕ in atTop, 3*Erdos366.MomentProof.bump (Real.log G) ≤ (G:ℝ)^(-A)) ∧
      Erdos366.SameGate.Separate shape ∧ (∀ l, occurs l shape) ∧
      Erdos366.SameGate.level shape = d.depth ∧
      (∀ {m : ℕ} (p : Plan D m), p.current = current → currentBands D p) ∧
      ∃ q : ∀ G : ℕ, Plan d G,
      costClause d sys p₀ pr cap (fun G => XZ d (q G)) ∧
      (∀ (rows : Matrix (Padded d) (Coord n S) (𝓞 E)), rowConditions d rows →
        ∀ (xo : Padded d ≃ Fin (Fintype.card (Padded d)))
        (yo : Coord n S ≃ Fin (Fintype.card (Coord n S))),
        tests d rows xo yo sys pr cap (fun G => XZ d (q G)) (fun G => first d (q G))) ∧
      (∀ᶠ G in atTop, ∃ (t : List (Move1493Wide D G cap))
        (a : Array1497Wide D p₀ t (baseWidth1514 D pr p₀ G)), q G = retain1595 d Y₀ a.p) ∧
      (∀ G, separates d (q G)) ∧
      ∀ᶠ G : ℕ in atTop, ∃ (r : Run1530 D sys p₀ pr cap Z C shape current G)
        (t : List (Move1493Wide D G cap)) (j : Fin (G^2)),
        sharpRun1552 D sys p₀ pr cap Z C shape current K r ∧ t.length < G ∧
        q G = separated1598 d (retain1595 d Y₀
          (schedule1530 D sys p₀ pr cap Z C shape current r t j).p) := by
  intro D
  obtain ⟨sys,hf,_⟩ := supply1492 E
  obtain ⟨K,p₀,Z,C,shape,current,ck,seq,rep,hC,hw,bump,sep,occ,level,cur,
    q,cost,split,live⟩ := costs1745 d sys pr cap hi hf primes hp
  refine ⟨sys,hf,K,p₀,Z,C,shape,current,ck,seq,rep,hC,hw,bump,sep,occ,level,cur,q,
    cost,?_,?_,split,live⟩
  · intro rows hr xo yo
    exact bothTests1496 d rows hr xo yo sys p₀ pr cap hp q seq cost
  · filter_upwards [live] with G h
    obtain ⟨r,t,j,_,_,eq⟩ := h
    obtain ⟨u,hu⟩ := separateArray1601 d Y₀ p₀ cap t
      (schedule1530 D sys p₀ pr cap Z C shape current r t j)
    exact ⟨t,u,eq.trans hu⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tests1746
