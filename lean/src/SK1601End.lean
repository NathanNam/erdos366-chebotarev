import SK1598End
import SK1600End
import SK187Plan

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

variable (T : Type) [Fintype T] (sys : WindowPrice.System E)
  (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) (cap : ℝ)

omit [IsGalois ℚ E] in
theorem separateArray1601 (t : List (Move1493Wide (blank1593 d T) G cap)) {W : ℝ}
    (u : Array1497Wide (blank1593 d T) p₀ t W) :
    ∃ a : Array1497Wide (blank1593 d T) p₀ t W,
      separated1598 d (retain1595 d T u.p) = retain1595 d T a.p := by
  exact ⟨⟨separated1598 (blank1593 d T) u.p,u.word,u.width,u.top⟩,rfl⟩

omit [IsGalois ℚ E] in
theorem select1601 (q : ∀ G : ℕ, Fin (G^2) → Plan (blank1593 d T) G)
    (hp : 0 < cap)
    (hu : candidateUpper d sys p₀ pr cap (fun G j => XZ d (retain1595 d T (q G j))))
    (hl : candidateLoss d sys p₀ pr cap (fun G j => XZ d (retain1595 d T (q G j)))) :
    ∃ p : ∀ G, Plan d G,
      costClause d sys p₀ pr cap (fun G => XZ d (p G)) ∧
      (∀ G, separates d (p G)) ∧
      ∀ G, 0 < G → ∃ j, p G = separated1598 d (retain1595 d T (q G j)) := by
  obtain ⟨a,ha,ok⟩ := plan187 d sys p₀ pr cap (fun G j => retain1595 d T (q G j)) hp hu hl
  refine ⟨fun G => separated1598 d (a G),?_,fun G => separates1598 d (a G),?_⟩
  · intro ε he
    filter_upwards [ok ε he] with G bound M hm hb h h₁ h₂
    rw [discrepancy1598]
    exact bound M hm hb h h₁ h₂
  · intro G hg
    obtain ⟨j,hj⟩ := ha G hg
    exact ⟨j,congrArg (separated1598 d) hj⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.separateArray1601
#print axioms Erdos366.Skeleton.Neutral.select1601
