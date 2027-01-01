import SK1502Width
import SK1502Slot
import SK1502Roll
import SK1502Capacity
import SK1501Mix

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


open Erdos366.BillIdentity Erdos366.RegisterGate Erdos366.ShadowGate
open Erdos366.UniformStep WindowPrice
open scoped BigOperators NumberField
set_option maxHeartbeats 4400000
set_option maxRecDepth 19000

variable (p : Plan d G) {J : Type} [Fintype J]
  (e : Fin p.A × Alphabet d ≃ Alphabet d × J) (i : Alphabet d) (j : J)

variable (R : J → List (Entry L E))
  (q : Erdos366.FixedTaps.Plan (E:=E) (small1499 d p e i) G p.tag (share d) (pad G) R [])
  (hc : ∀ a l w k, q.coord a l w k = (atom1499 d p e i a).leaf l k (w a))

include hc in
omit [IsGalois ℚ E] in
theorem unitMark1502 (z : {z // z ∈ expand (batch G) (R j ++ [])}) :
    (q.mark j z).test = paid1502 d p e i j z.val.1 z.val.2 := by
  simp only [Mark.test, Erdos366.FixedTaps.Plan.mark, fixedMark, paid1502, hc]

include hc in
omit [IsGalois ℚ E] in
theorem markList1502 (hr : (R j).Perm (entries1502 d p e i j)) :
    (((expand (batch G) (R j ++ [])).attach.map (q.mark j)).map Mark.test).sum =
      atomPull1499 d p e i j (pieceMarkers228 d p (e.symm (i,j)).1 (e.symm (i,j)).2) := by
  rw [List.map_map]
  have ht : ∀ z : {z // z ∈ expand (batch G) (R j ++ [])},
      (Mark.test ∘ q.mark j) z = paid1502 d p e i j z.val.1 z.val.2 :=
    unitMark1502 d p e i j R q hc
  rw [funext ht, attached1502 (expand (batch G) (R j ++ [])) (fun z : Entry L E × Fin (batch G) => paid1502 d p e i j z.1 z.2),
    List.append_nil, expand1502 (batch G) _ (paid1502 d p e i j),
    (hr.map (fun r => ∑ b, paid1502 d p e i j r b)).sum_eq]
  unfold entries1502 pieceMarkers228
  rw [List.map_append, List.sum_append, map_add, splitWindow1502, splitWindow1502]

include hc in
omit [IsGalois ℚ E] in
theorem markerTable1502 (hr : ∀ j, (R j).Perm (entries1502 d p e i j))
    (order : List J) (ho : order.Perm Finset.univ.toList) :
    tests (q.marks order) = requests1501 d p e i := by
  unfold Erdos366.BillIdentity.tests Erdos366.FixedTaps.Plan.marks requests1501
  rw [flatten1502, (ho.map (fun a => (((expand (batch G) (R a ++ [])).attach.map (q.mark a)).map Mark.test).sum)).sum_eq,Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun k _ => markList1502 d p e i k R q hc (hr k)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.unitMark1502
#print axioms Erdos366.Skeleton.Neutral.markList1502
#print axioms Erdos366.Skeleton.Neutral.markerTable1502
