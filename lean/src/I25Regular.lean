import I25Whole

namespace Erdos366.Prices.Interp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A B ν X : Type} [Field A] [Field B] [Finite ν] [Finite X]
variable {a : Arena A B} {p : PriceAt B} {v : AbsoluteValue A ℝ}

variable {J : Type} {Q : PlanePrice v} (r : Lifted Q)

theorem whole_joint {S : Type} (L : Layout S X) (P : X → MvPolynomial J A)
    (hP : P ≠ 0) :
    ConvexOn ℝ Set.univ (fun z : (S → Plane) × (J → ℝ) =>
      (whole r z.2).price.real (L.map z.1) (insertPoly ∘ P)) := by
  obtain ⟨s,T,he⟩ := finite_presentation P
  let f : ↥s ↪ J := ⟨Subtype.val,Subtype.val_injective⟩
  subst P
  have ht : T ≠ 0 := fun hz => hP (funext fun x => by simp [hz])
  let projectPair (x : (S → Plane) × (J → ℝ)) := (x.1, x.2 ∘ f)
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have h := (joint_poly r L T ht).2 (Set.mem_univ (projectPair x))
    (Set.mem_univ (projectPair y)) ha hb hab
  have he' (z : (S → Plane) × (J → ℝ)) :=
    (whole r z.2).finite f (L.map z.1) T
  exact le_trans (he' (a • x + b • y)).le
    (h.trans_eq (congrArg₂ (· + ·) (congrArg (a • ·) (he' x).symm)
      (congrArg (b • ·) (he' y).symm)))

/-- Every measurable family of input coordinates gives measurable
output coordinates, including for tensors of genuine fractions. -/
theorem whole_measurable {ι : Type*} [MeasurableSpace ι] {u : ι → AbsoluteValue A ℝ}
    (P : ∀ i, PlanePrice (u i)) (R : ∀ i, Lifted (P i))
    (hm : ∀ {Y : Type} [Finite Y] (M : Layout Plane Y) (U : Y → A),
      Measurable (fun i => (P i).real M U))
    (w : J → ℝ) (L : Layout Plane X) (T : X → RatFunField J A) :
    Measurable (fun i => (whole (R i) w).price.real L T) := by
  refine measurable_fractions (fun i => (whole (R i) w).price) ?_ L T
  intro Y _ M U
  obtain ⟨s,V,he⟩ := finite_presentation U
  let f : ↥s ↪ J := ⟨Subtype.val,Subtype.val_injective⟩
  subst U
  have h := measurable_polynomial P hm R (w ∘ f) M V
  exact (funext (fun i => (whole (R i) w).finite f M V)).symm ▸ h

end
end Erdos366.Prices.Interp
