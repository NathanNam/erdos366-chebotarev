import SK1760End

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
set_option maxHeartbeats 685000
set_option maxRecDepth 13500


open Erdos366.RunFactors Erdos366.QuotientTerm Erdos366.CascadeGate Erdos366.TwoCuts
open Erdos366.BaseChange Erdos366.PacketCosts Erdos366.DigitPrice
open Erdos366.RawPacket Erdos366.ShadowGate Erdos366.UniformStep
open Module Erdos366.LinearGate
open scoped NumberField

open Erdos366.RingGate Erdos366.MomentProof Erdos366.ShadowAngles
open Erdos366.Skeleton.Prime

local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀

theorem select1766 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L) (K : ℝ)
    (hi : Imaginary E) (primes : PrincipalIntervals)
    (seq : splitSequence E pr p₀) (rep : Represents sys Z) (hC : 1 ≤ C)
    (hp : 0 < cap) (scale : Tendsto (fun G => baseWidth1514 D₀ pr p₀ G / (G:ℝ)^100) atTop (𝓝 1))
    (cur : ∀ {m : ℕ} (p : Plan D₀ m), p.current = current → currentBands D₀ p)
    (Good : ∀ G, Run1530 D₀ sys p₀ pr cap Z C shape current G → Prop)
    (all : ∀ᶠ G : ℕ in atTop, ∃ r : Run1530 D₀ sys p₀ pr cap Z C shape current G,
      sharpRun1552 D₀ sys p₀ pr cap Z C shape current K r ∧ Good G r) :
    ∃ q : ∀ G : ℕ, Plan d G,
      costClause d sys p₀ pr cap (fun G => XZ d (q G)) ∧ (∀ G, separates d (q G)) ∧
      ∀ᶠ G : ℕ in atTop, ∃ (r : Run1530 D₀ sys p₀ pr cap Z C shape current G) (t : List (Move1493Wide D₀ G cap)) (j : Fin (G^2)),
        sharpRun1552 D₀ sys p₀ pr cap Z C shape current K r ∧ Good G r ∧ t.length < G ∧
        q G = separated1598 d (retain1595 d Y₀
          (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j).p) := by
  let U := fun G (r : Run1530 D₀ sys p₀ pr cap Z C shape current G) => sharpRun1552 D₀ sys p₀ pr cap Z C shape current K r ∧ Good G r
  have sel : selection1591 D₀ sys p₀ pr cap Z C shape current U := by
    refine sweepOnly1591 D₀ sys p₀ pr cap Z C shape current U seq rep hC hp scale ?_
    filter_upwards [all, terminalSweep1589 D₀ sys p₀ pr cap Z C shape current seq K hC cur]
      with G run cost
    obtain ⟨r,hr⟩ := run
    exact ⟨r,hr,cost r hr.1⟩
  obtain ⟨f,upper,live⟩ := family1597 D₀ sys p₀ pr cap Z C shape current U sel
  obtain ⟨_,ret⟩ := upper1597 d sys p₀ pr cap Y₀ f hp upper
  have neg := loss1744 d primes hi sys p₀ pr cap Z C shape current cur seq hp rep hC K f
    (by
      filter_upwards [live] with G off
      obtain ⟨r,t,sharp,ht,eq⟩ := off
      exact ⟨r,t,sharp.1,ht,eq⟩) upper
  obtain ⟨q,cost,split,chosen⟩ := select1601 d Y₀ sys p₀ pr cap f hp ret neg
  refine ⟨q,cost,split,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), live] with G hG offer
  obtain ⟨r,t,sharp,ht,exactPlan⟩ := offer
  obtain ⟨j,hj⟩ := chosen G hG
  exact ⟨r,t,j,sharp.1,sharp.2,ht,by rw [hj,exactPlan j]⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.select1766
