import SK1531End
import Mathlib.LinearAlgebra.Matrix.Nonsingular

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


open Matrix Module
set_option maxHeartbeats 5000000

theorem smallMinor1548 {K I J : Type} [Field K] [Fintype I] [Fintype J]
    (v : I → J → K) :
    ∃ n : ℕ, n ≤ Fintype.card I ∧ ∃ (f : Fin n → I) (g : Fin n → J),
      Function.Injective f ∧ Function.Injective g ∧
      (Matrix.of fun a b => v (f a) (g b)).det ≠ 0 ∧
      Submodule.span K (Set.range (v ∘ f)) = Submodule.span K (Set.range v) := by
  obtain ⟨A,a,ha,hspan,hind⟩ := exists_linearIndependent' K v
  let := Fintype.ofInjective a ha
  let n := Fintype.card A
  let e : Fin n ≃ A := (Fintype.equivFin A).symm
  let f := a ∘ e
  let M : Matrix (Fin n) J K := Matrix.of (v ∘ f)
  have hr : LinearIndependent K M.row := hind.comp e e.injective
  obtain ⟨B,b,hb,hc,hl⟩ := exists_linearIndependent' K M.col
  let := Fintype.ofInjective b hb
  have eq : Fintype.card B = n := by
    rw [← finrank_span_eq_card hl,hc,← M.rank_eq_finrank_span_cols,
      hr.rank_matrix,Fintype.card_fin]
  let e' : Fin n ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_fin,eq])
  refine ⟨n,Fintype.card_le_of_injective a ha,f,b ∘ e',
    ha.comp e.injective,hb.comp e'.injective,?_,?_⟩
  · apply Matrix.nonsingular_iff_det_ne_zero.mp
    apply Matrix.Nonsingular.of_linearIndependent_col
    exact hl.comp e' e'.injective
  · have h : Set.range (v ∘ f) = Set.range (v ∘ a) := by
      change Set.range ((v ∘ a) ∘ e) = _
      exact e.surjective.range_comp _
    rw [h,hspan]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.smallMinor1548
