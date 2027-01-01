import SK182FlagRank
import SK158Layer
import AL21Data

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory Erdos366 Erdos366.SourceLists
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (b : Stage d) (g : Gal(E/ℚ)) (u : ℝ)

/-- Enumerate active indices once for the whole list, using only the
order function when choosing the enumeration. -/
def listAssembly182 (o : Coord n S → ℕ) (r : Coord n S → Coord n S → E) :
    Batch E (Fintype.card (Coord n S)) :=
  List.ofFn fun j : Fin (Fintype.card {i : Coord n S // 1 ≤ o i}) =>
    let i := ((Fintype.equivFin {i : Coord n S // 1 ≤ o i}).symm j).val
    (o i, (rank182 d (SlotEnergy.block i)).val, fun z => r i (b.yOrd.symm z))

def batch182 : Batch E (Fintype.card (Coord n S)) :=
  listAssembly182 d b (finalOrders d.scalar n g u) (d.rows.finalRows g u)

theorem listLength182 : (batch182 d b g u).length = Fintype.card (Live d g u 1) :=
  List.length_ofFn

def liveEquiv182 : SourceLists.Idx (batch182 d b g u) ≃ Live d g u 1 :=
  (finCongr (listLength182 d b g u)).trans (Fintype.equivFin (Live d g u 1)).symm

variable (j : SourceLists.Idx (batch182 d b g u))

theorem listEntry182 :
    (batch182 d b g u).get j =
      (finalOrders d.scalar n g u (liveEquiv182 d b g u j).val,
        (rank182 d (SlotEnergy.block (liveEquiv182 d b g u j).val)).val,
        stageRow d b g u 1 (liveEquiv182 d b g u j)) := by
  rw [List.get_eq_getElem]
  unfold batch182 listAssembly182
  rw [List.getElem_ofFn]
  rfl

theorem listOrder182 :
    SourceLists.orders (batch182 d b g u) j =
      finalOrders d.scalar n g u (liveEquiv182 d b g u j).val :=
  congrArg Prod.fst (listEntry182 d b g u j)

theorem listLabel182 :
    labels (batch182 d b g u) j =
      (rank182 d (SlotEnergy.block (liveEquiv182 d b g u j).val)).val :=
  congrArg (fun x => x.2.1) (listEntry182 d b g u j)

theorem listRow182 :
    coeffs (batch182 d b g u) j = stageRow d b g u 1 (liveEquiv182 d b g u j) :=
  congrArg (fun x => x.2.2) (listEntry182 d b g u j)

theorem listPositive182 : 0 < SourceLists.orders (batch182 d b g u) j := by
  rw [listOrder182]
  exact (liveEquiv182 d b g u j).property

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.listAssembly182
#print axioms Erdos366.Skeleton.Neutral.batch182
#print axioms Erdos366.Skeleton.Neutral.listLength182
#print axioms Erdos366.Skeleton.Neutral.liveEquiv182
#print axioms Erdos366.Skeleton.Neutral.listEntry182
#print axioms Erdos366.Skeleton.Neutral.listOrder182
#print axioms Erdos366.Skeleton.Neutral.listLabel182
#print axioms Erdos366.Skeleton.Neutral.listRow182
#print axioms Erdos366.Skeleton.Neutral.listPositive182
