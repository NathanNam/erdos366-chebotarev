import T5Statement

namespace Erdos366.Prices.Tap
open Erdos366.Prices.Body Erdos366.Prices.Cone Erdos366.Prices.Mixing
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K X D : Type} [Field K] {v : AbsoluteValue K ℝ}

open scoped RealInnerProductSpace

theorem width_union_hull {A B : Finset Plane} (ha : A.Nonempty)
    (hb : (B : Set Plane) ⊆ convexHull ℝ (A : Set Plane)) :
    circleWidth (A ∪ B) = circleWidth A := by
  have hu : (A ∪ B).Nonempty := ha.mono Finset.subset_union_left
  unfold circleWidth
  rw [dite_eq_left hu, dite_eq_left ha]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  let p := fun x : Plane => projection x θ
  let m := A.sup' ha p
  have hcv : Convex ℝ {x : Plane | ⟪normal θ,x⟫ ≤ m} :=
    convex_halfSpace_le ((innerₗ Plane) (normal θ)).isLinear _
  have hm : (A : Set Plane) ⊆ {x : Plane | ⟪normal θ,x⟫ ≤ m} := by
    intro x hx
    change ⟪normal θ,x⟫ ≤ m
    rw [real_inner_comm, projection_eq]
    exact Finset.le_sup' p hx
  change (A ∪ B).sup' hu p = m
  apply le_antisymm
  · refine Finset.sup'_le hu p (fun x hx => ?_)
    have h : ⟪normal θ,x⟫ ≤ m := (Finset.mem_union.mp hx).elim (fun h => hm h)
      (fun h => convexHull_min hm hcv (hb h))
    rw [real_inner_comm, projection_eq] at h
    exact h
  · exact Finset.sup'_le ha p (fun x hx => Finset.le_sup' p
      (Finset.mem_union_left B hx))

theorem free_in_hull {I : Type} [Fintype I] [Fintype D] [Nonempty D]
    (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    {Z : Format} {S : I → Z.Index → K} (hS : ∀ i, Z.cut.Decay v (S i))
    (hn : total S ≠ 0) (f : I → D) {A B : Finset Plane} (ha : A.Nonempty)
    (ht : HasCopies Z.cut S f A) (hb : (B : Set Plane) ⊆ convexHull ℝ (A : Set Plane)) :
    ordinary P (Z.cut.prod (finiteCut (sites B D))) (withTaps S f B) =
      ordinary P Z.cut (total S) :=
  no_extra_cost hv P hS hn f ha ht B (width_union_hull ha hb)

end
end Erdos366.Prices.Tap
