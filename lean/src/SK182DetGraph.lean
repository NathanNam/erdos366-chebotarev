import SK182DetBranch
import SK182DetCompare
import SK182Level
import SK182ListData
import SK182ListLevels

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet
open Global366.RealLocal Erdos366.SourceLists
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8900

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (b : Stage d)

open Erdos366.Cells Erdos366.Leading

/-- For the actual lists, at every positive frequency, both the
numerator and the complete padded-row denominator pass through g. -/
theorem detSlot182 (hp : padded d b) (v : FinPlace E) (e : E →+* ℂ_[v.resPrime])
    (g : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) :
    ‖branch182 v e g (sourceDet (tileFamily178 d v.resPrime)
        (tag (v := v) e (tileG182 d)) (tileQ182 d) (tilePos182 d b)
        (graphRows182 d b) (listData182 d b v e) (branch182 v e g) u)‖ =
        ‖e (g (transformedDet d b g u))‖ := by
  rw [sourceDet, listAt182 d b v e g u hu]
  -- The abstract source determinant uses classical equality on the
  -- index type. Preserve this instance on the concrete dependent sum.
  let : DecidableEq (TileIndex178 d) := Classical.typeDecidableEq _
  have eq := detListed182 d b (F := ℂ_[v.resPrime]) (J := slot182 d v e g u)
    (K := Erdos366.SourceLists.Idx (batch182 d b g u)) (branch182 v e g)
    (oldOrder (tag (v := v) e (tileG182 d)) (tileQ182 d) (tileFamily178 d v.resPrime)
      u (branch182 v e g)) (oldVec182 d b v e g u)
    (orders (batch182 d b g u)) (coeffs (batch182 d b g u)) hp g hu
    (old182 d v e g hu) (liveEquiv182 d b g u) (oldOrder182 d v e g hu)
    (fun j => (listOrder182 d b g u j).symm) (before182 d b v e g)
    (listRow182 d b g u) (independentOld182 d b v e g hp hu)
    (listLI182 d b g u hu) (fun k hk => (levelOld182 d b v e g hu hk).trans
      (listLevel182 d b g u hp hu hk).symm)
  have hb (z : E) : branch182 v e g z = e (g z) := rfl
  rw [← hb (transformedDet d b g u)]
  exact eq

open MeasureTheory

/-- Equality with the local graph term in the exact normalization of
the ordered formula. No hypothesis on a pricing system is used. -/
theorem detGraph182 (hD : d.Regular) (hp : padded d b) (p : Nat.Primes)
    (w : PPlace E p.val) :
    (∫ u in Set.Ioi (0:ℝ), original (tileFamily178 d w.val.resPrime)
      (tag (v := w.val) (Erdos366.SplitDigits.incl w.val) (tileG182 d))
      (tileQ182 d) (tilePos182 d b) (graphRows182 d b)
      (listData182 d b w.val (Erdos366.SplitDigits.incl w.val)) u) = graphNu d b p w :=
  detIntegral182 d b hD p w (listData182 d b w.val (Erdos366.SplitDigits.incl w.val))
    (fun g _ hu _ =>
    detSlot182 d b hp w.val (Erdos366.SplitDigits.incl w.val) g hu)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.detSlot182
#print axioms Erdos366.Skeleton.Neutral.detGraph182
