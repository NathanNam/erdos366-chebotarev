import SK1559Cells
import CB77Finish
import U68Guard
import SK1546Cell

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


open Global366.GainLink.Packet
open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Erdos366.DriftGate Erdos366.QuotientTerm Erdos366.CoordinateGate Erdos366.MarkerGate
open Erdos366.RingGate Erdos366.Product
open MeasureTheory Set
open scoped NumberField BigOperators
set_option maxHeartbeats 6800000
set_option maxRecDepth 18000
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (g : Gal(E/ℚ))

theorem guard1576 (I : Sector) (D : Band) {H T : ℝ} {k j J N r s : ℕ}
    (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ N) (hr : J+N-1 ≤ r) (hs : r < s)
    (hj : j ≤ J) (hk : k ≤ j) (hH : 0 ≤ H) (hT : H ≤ T)
    (he : D.hi*T ≤ top v.resPrime N r s) :
    arithmetic Z I (incl v) g 0 k r s (rise 0 H (Ico D.lo D.hi)) ≤
    arithmetic Z I (incl v) g 0 j r s (rise 0 T (Icc D.lo D.hi)) := by
  refine (guard_jet Z I (incl v) g hκ hJ hn hr hs hj hk (isBand_Icc D.pos D.hi)
    (hH.trans hT) ?_ ((isBand_Ico D.pos D.hi).window_rise 0 H) ?_ ?_).2
  · exact Eventually.of_forall fun _ hx =>
      (mul_le_mul_of_nonneg_right hx.2 (hH.trans hT)).trans he
  · refine Eventually.of_forall fun x hx => rise_of_notMem _ _ ?_
    exact fun h => hx ⟨h.1,h.2.le⟩
  · refine Eventually.of_forall fun x _ => ?_
    by_cases hx : x ∈ Ico D.lo D.hi
    · rw [rise_of_mem _ _ hx,max_eq_right hH]
      exact hT
    · rw [rise_of_notMem _ _ hx]
      exact hH.trans hT

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.guard1576
