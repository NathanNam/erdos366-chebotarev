import SK1767End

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
set_option maxHeartbeats 950000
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

omit [IsGalois ℚ E] in
theorem reserve1768 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L) (K : ℝ)
    (rep : Represents sys Z) (seq : splitSequence E pr p₀) (hC : 1 ≤ C)
    (hp : 0 < cap) (scale : Tendsto (fun G => baseWidth1514 D₀ pr p₀ G / (G:ℝ)^100) atTop (𝓝 1))
    (bump : ∀ A : ℝ, ∀ᶠ G : ℕ in atTop, 3*Erdos366.MomentProof.bump (Real.log G) ≤ (G:ℝ)^(-A))
    (cur : ∀ {m : ℕ} (p : Plan D₀ m), p.current = current → currentBands D₀ p)
    (q : ∀ G : ℕ, Plan d G)
    (live : ∀ᶠ G : ℕ in atTop, ∃ (r : Run1530 D₀ sys p₀ pr cap Z C shape current G)
        (t : List (Move1493Wide D₀ G cap)) (j : Fin (G^2)),
        sharpRun1552 D₀ sys p₀ pr cap Z C shape current K r ∧
        uniformRun1765 D₀ sys p₀ pr cap Z C shape current r ∧ t.length < G ∧
        q G = separated1598 d (retain1595 d Y₀
          (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j).p)) :
    geometry d q ∧ priorReserve d sys pr q := by
  have hg := shape1767 d sys p₀ pr cap Z C shape current K seq hC hp scale bump cur q live
  refine ⟨hg,reserve231 d sys pr q hg ?_ ?_⟩
  · intro m
    filter_upwards [live,zero1750 D₀ sys p₀ pr cap Z C shape current seq rep hC m] with G off estimate
    obtain ⟨r,t,j,_,_,ht,eq⟩ := off
    rw [eq]
    intro l _ hl a c
    let p := (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j).p
    exact (congrArg abs (kept1755 d sys pr l Y₀ p 0 a c)).le.trans
      (estimate r t ht j l (by omega) a (letters1595 d Y₀ c))
  · intro k _
    have : Nonempty (Current d) := ⟨.inr (.inl 0)⟩
    filter_upwards [live,endpoints1759 D₀ sys p₀ pr cap Z C shape current seq rep hC hp K
      (I:=Current d) k] with G off estimate
    obtain ⟨r,t,j,h,_,ht,eq⟩ := off
    rw [eq]
    let p := (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j).p
    let b : Current d → Alphabet d := fun x => .inr (.inr x)
    obtain ⟨w,hw'⟩ := estimate r h t ht j (letters1595 d Y₀ ∘ b)
    refine ⟨w,?_⟩
    intro f i lo hi'
    have both := hw' i lo hi'
    exact ⟨(congrArg abs (discrepancy1760 d sys pr i b Y₀ p w)).le.trans both.1,
      (congrArg abs (discrepancy1760 d sys pr (G^40+i) b Y₀ p w)).le.trans both.2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reserve1768
