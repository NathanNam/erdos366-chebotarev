import SK1591End
import SK1529End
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

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
omit [IsGalois ℚ E]

theorem family1597 (Good : ∀ G, Run1530 d sys p₀ pr cap Z C shape current G → Prop)
    (sel : selection1591 d sys p₀ pr cap Z C shape current Good) :
    ∃ q : ∀ G : ℕ, Fin (G^2) → Plan d G,
      candidateUpper1529 d sys p₀ pr cap (fun G j => XZ d (q G j)) ∧
      ∀ᶠ G : ℕ in atTop, ∃ (r : Run1530 d sys p₀ pr cap Z C shape current G)
        (t : List (Move1493Wide d G cap)), Good G r ∧ t.length < G ∧
        ∀ j, q G j = (schedule1530 d sys p₀ pr cap Z C shape current r t j).p := by
  obtain ⟨N,r,s,keep,len,upper⟩ := sel
  let base := (schedule1530 d sys p₀ pr cap Z C shape current (r (N+1) (by omega))
    (s (N+1)) ⟨0,by positivity⟩).p
  let q := fun (G : ℕ) (j : Fin (G^2)) => if hg : N ≤ G then
    (schedule1530 d sys p₀ pr cap Z C shape current (r G hg) (s G) j).p else blank187 d base
  refine ⟨q,?_,?_⟩
  · intro ε he
    filter_upwards [upper ε he,eventually_ge_atTop N] with G h hg j
    simp only [q,dite_eq_left hg]
    exact h hg j
  · filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with G hg pos
    refine ⟨r G hg,s G,keep G hg,len G pos,?_⟩
    intro j
    simp only [q,dite_eq_left hg]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.family1597
