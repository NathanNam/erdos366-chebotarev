import SK1583Generic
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


open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2200000
set_option maxRecDepth 20500
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1530 d sys p₀ pr cap Z₀ C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
open WindowPrice Erdos366.TwoCuts
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

theorem coverCost1583 :
    let q := schedule1530 d sys p₀ pr cap Z₀ C shape current r t j
    let b := liveCell1552 d sys p₀ pr cap Z₀ C shape current r t j
    ∀ P : (Fin q.p.A × Alphabet d) → Read Z.series (fun _ => (XZ d q.p).env),
    (∀ x, (P x).Realizes (fun i =>
      ((b x.1 x.2).body (Z.series.lab i)).comap (fun u => u x))) →
    ∃ c z : Family (XZ d q.p).Ω,
      (Finset.univ.sup P).Realizes (fun i => z (Z.series.lab i)) ∧
      ((XZ d q.p).background.read Z).Realizes (fun i => c (Z.series.lab i)) ∧
      Covers Z (XZ d q.p).env c z (∑ _ : Fin q.p.A × Alphabet d, phase1503 E r.tree G) := by
  intro q b P hp
  exact generic1583 d Z q.p (fun x => (b x.1 x.2).body) (phase1503 E r.tree G)
    (fun x => pieceCode1505 (b x.1 x.2)) P hp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coverCost1583
