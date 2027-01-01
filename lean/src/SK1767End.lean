import SK1766End
import SK1763End
import SK1762End
import SK1754End
import SK1602End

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
theorem shape1767 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L) (K : ℝ)
    (seq : splitSequence E pr p₀) (hC : 1 ≤ C)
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
    geometry d q := by
  refine shape1602 d Y₀ p₀ pr cap (baseWidth1514 D₀ pr p₀) q hp seq scale ?_ ⟨?_,?_⟩
  · filter_upwards [live] with G h
    obtain ⟨r,t,j,_,_,_,eq⟩ := h
    obtain ⟨u,hu⟩ := separateArray1601 d Y₀ p₀ cap t
      (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j)
    exact ⟨t,u,eq.trans hu⟩
  · refine firstShape1763 d sys p₀ pr cap Z C shape current seq hC K cur q ?_
    filter_upwards [live] with G h
    obtain ⟨r,t,j,hs,_,ht,eq⟩ := h
    exact ⟨r,t,j,hs,ht,eq⟩
  · intro m
    filter_upwards [live,tags1754 d sys p₀ pr cap Z C shape current bump m,
      selectedMean1762 d sys p₀ pr cap Z C shape current seq cur m] with G h tag mean
    obtain ⟨r,t,j,_,hu,ht,eq⟩ := h
    rw [eq]
    intro l
    exact ⟨tag r t j l,fun a i => mean r hu t ht j a i l⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shape1767
