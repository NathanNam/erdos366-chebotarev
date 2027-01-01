import SK182ListBatch
import AL21Mass
import SK182Tiles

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.SourceLists Global366.GainLink.Packet Global366.GainLink
variable (b : Stage d) (g : Gal(E/ℚ)) (u : ℝ)

theorem countList182 (h : Option S) :
    listOrder (batch182 d b g u) (rank182 d h).val =
      ((∑ i, ShortRows.orders d h g u i : ℕ) : ℝ) := by
  let f (i : Coord n S) := if block i = h then (finalOrders d.scalar n g u i : ℝ) else 0
  have hl : listOrder (batch182 d b g u) (rank182 d h).val =
      ∑ i : Live d g u 1, f i.val := by
    refine Fintype.sum_equiv (liveEquiv182 d b g u) _ _ fun i => ?_
    simp only [listLabel182, listOrder182, Fin.val_inj, Equiv.apply_eq_iff_eq, f]
  rw [hl]
  have he := Fintype.sum_subtype_add_sum_subtype (fun j => 1 ≤ finalOrders d.scalar n g u j) f
  have hz : (∑ j : {i // ¬1 ≤ finalOrders d.scalar n g u i}, f j.val) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have ho : finalOrders d.scalar n g u j.val = 0 := Nat.eq_zero_of_not_pos j.property
    simp [f,ho]
  rw [hz,add_zero] at he
  rw [he,Fintype.sum_sum_type]
  cases h with
  | none =>
    simp [f,block,ShortRows.orders,ShortRows.Idx,ShortRows.size,ShortRows.column]
    rfl
  | some s =>
    simp [f,block,ShortRows.orders,ShortRows.Idx,ShortRows.size,ShortRows.column]
    change _ = ((Finset.univ : Finset (Fin 1)).card : ℝ) * _
    simp

omit [IsGalois ℚ E] in
theorem blockProfile182 (h : Option S) :
    d.mesh.Step (fun σ x => ∑ i, ShortRows.orders d h σ x i) := by
  refine ⟨d.mesh.positive,d.mesh.increasing,?_,?_⟩
  · intro σ m hm x hx
    exact Finset.sum_congr rfl fun i _ =>
      congrFun (Component.orders_steps d.mesh d.rows d.step d.scalarStep σ m hm x hx)
        (ShortRows.column n h i)
  · intro σ x hx hout
    apply Finset.sum_eq_zero
    intro i _
    apply Nat.eq_zero_of_not_pos
    intro hpos
    let a := (d.rows.basis σ x hx 1 one_pos).reindex ⟨ShortRows.column n h i,hpos⟩
    exact (Nat.ne_of_gt (show 0 < counts d.marked a.val σ x from a.property))
      ((d.step a.val).off_grid σ x hx hout)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.countList182
#print axioms Erdos366.Skeleton.Neutral.blockProfile182
