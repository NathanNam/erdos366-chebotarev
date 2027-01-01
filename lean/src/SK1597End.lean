import SK1597Witness
import SK1596End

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
omit [IsGalois ℚ E]
variable (T : Type) [Fintype T] (q : ∀ G : ℕ, Fin (G^2) → Plan (blank1593 d T) G)

theorem upper1597 (hc : 0 < cap) (hu : candidateUpper1529 (blank1593 d T) sys p₀ pr cap
    (fun G j => XZ (blank1593 d T) (q G j))) :
    candidateUpper1529 d sys p₀ pr cap (fun G j => XZ d (retain1595 d T (q G j))) ∧
    candidateUpper d sys p₀ pr cap (fun G j => XZ d (retain1595 d T (q G j))) := by
  suffices h : candidateUpper1529 d sys p₀ pr cap
      (fun G j => XZ d (retain1595 d T (q G j))) from
    ⟨h,restrict1529 d sys p₀ pr cap _ h⟩
  intro ε he
  filter_upwards [hu ε he] with G h j M hm hb u ha hh
  have pos : 1 ≤ Real.exp ((G:ℝ)^4) := Real.one_le_exp (by positivity)
  obtain ⟨N,k,hn,hb',ha',hh',eq⟩ :=
    match1596 d sys p₀ pr T (q G j) pos hc.le M hm hb u ha hh
  exact eq.ge.trans (h j N hn hb' k ha' hh')

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.upper1597
