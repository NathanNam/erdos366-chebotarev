import Z19Join

namespace Erdos366.Aligned
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Diagonal Erdos366.Sep
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {α β : Type} (b : Plane)
theorem joint_defect {P Q R T : Probe L I X} :
    (P ⊔ R).defect (Q ⊔ T) ≤ P.defect Q + R.defect T := by
  refine (Probe.defect_triangle _ (Q ⊔ R) _).trans
    (add_le_add (Probe.defect_sup_right _ _ _) ?_)
  rw [sup_comm, sup_comm Q T]
  exact Probe.defect_sup_right _ _ _

theorem coord_defect [Fintype α] (P Q : α → Probe L I X) :
    (Probe.pi P).defect (Probe.pi Q) = ∑ j, (P j).defect (Q j) := by
  have h : Probe.pi P ⊔ Probe.pi Q = Probe.pi (fun j => P j ⊔ Q j) := by
    refine le_antisymm (Probe.le_iff.mpr fun W y => ?_) (Probe.le_iff.mpr fun W y => ?_)
    all_goals
      intro hy
      simp only [World.has_sup,World.has_pi,forall_and] at hy ⊢
      exact hy
  simp only [Probe.defect,h,Probe.len_pi,Finset.sum_sub_distrib]

theorem fold_defect (P Q : α → Probe L I X) (U : List α) (err : α → ℝ)
    (h : ∀ j, (P j).defect (Q j) ≤ BProbe.scale u I (err j)) :
    (U.foldr (fun j T => T ⊔ P j) (Probe.tap b)).defect
      (U.foldr (fun j T => T ⊔ Q j) (Probe.tap b)) ≤
      BProbe.scale u I (U.map err).sum := by
  induction U with
  | nil => simp
  | cons i U ih =>
    rw [List.foldr_cons,List.foldr_cons,List.map_cons,List.sum_cons,map_add,add_comm]
    exact joint_defect.trans (add_le_add ih (h i))

end
end Erdos366.Aligned
