import SK182Count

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


open Global366.GainLink.Packet Global366.GainLink
open Erdos366.Skeleton.ShortRows

omit [IsGalois ℚ E] in
theorem partition184 (hd : d.Regular) : partition d d.mesh := by
  refine ⟨fun i hi => ⟨i,hi,rfl⟩,?_,?_⟩
  · intro g h i u hu hout
    apply Nat.eq_zero_of_not_pos
    intro hpos
    let a := (d.rows.basis g u hu 1 one_pos).reindex ⟨column n h i,hpos⟩
    apply (Nat.ne_of_gt (show 0 < counts d.marked a.val g u from a.property))
    apply (d.step a.val).off_grid g u hu
    intro hx
    exact hout.elim (not_lt_of_ge hx.1) (not_lt_of_ge hx.2.le)
  · intro g m hm u hu v hv h i
    have hu' := Set.Ioo_subset_Ico_self hu
    have hv' := Set.Ioo_subset_Ico_self hv
    have eq := Component.orders_steps d.mesh d.rows d.step d.scalarStep g m hm
    refine ⟨congrFun ((eq u hu').trans (eq v hv').symm) (column n h i),?_⟩
    intro _ j
    rw [hd g m hm u hu',hd g m hm v hv']

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.partition184
