import SK1694End
import SK1718End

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


open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.QuotientTerm Erdos366.GroupOrder Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀

theorem length1742 {k e : ℕ} (B : Board L E G k e) (u : Fin (lengthOf B) → ℝ)
    (m : Fin G) (κ : ℝ) (hκ : 0 < κ) (j : Fin (G^2)) (i : Fin d.mesh.N) :
    (newer1694 D₀ B u m κ hκ (j,i)).len = (piece1567 d i).len := by
  calc
    _ = (piece1567 D₀ i).len := by
      unfold newer1694 band1568
      rw [Band.len_scale]
    _ = (piece1567 d i).len := rfl

theorem phase1742 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (H : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L)
    (r : Run1530 D₀ sys p₀ pr H Z₀ C shape current G)
    (t : List (Move1493Wide D₀ G H)) (j j₀ : Fin (G^2)) :
    let q := schedule1530 D₀ sys p₀ pr H Z₀ C shape current r t
    (∑ _ : Fin (q j).p.A × (Alphabet d ⊕ Y₀), phase1503 E r.tree G) =
    (∑ _ : Fin (q j₀).p.A × (Alphabet d ⊕ Y₀), phase1503 E r.tree G) := by
  intro q
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.length1742
#print axioms Erdos366.Skeleton.Neutral.phase1742
