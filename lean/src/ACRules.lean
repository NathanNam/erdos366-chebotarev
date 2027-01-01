import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

/-! Tensor functionals in Prices 121–186. The only matrix inequality
is for one integral matrix operating on one leg at one site. -/
namespace Erdos366.Prices
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {K : Type} [Field K]

/-- Each summand uses a separate set of local coordinates at every site.
The coordinate sets can be enlarged by unused coordinates. -/
def Blocks {X I : Type} (s : Finset Plane) (L : Layout Plane X) (T : I → X → K) : Prop :=
  ∃ label : Plane → X → I, (∀ a ∈ s, L.At a (label a)) ∧
    ∀ a ∈ s, ∀ i x, T i x ≠ 0 → label a x = i

/-- The valuation is encoded by its absolute value, v(c) = exp(-val(c)).
Zero arrays have value bottom. Finite empty formats contain only zero. -/
structure Functional (W : Finset Plane → ℝ) (v : AbsoluteValue K ℝ) where
  val {X : Type} [Finite X] (L : Layout Plane X) (T : X → K) : WithBot ℝ
  zero {X : Type} [Finite X] {L : Layout Plane X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  reindex {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
      (L : Layout Plane X) (M : Layout Plane Y) (e : X ≃ Y) (h : L = M.comap e)
      (T : X → K) (U : Y → K) (he : ∀ x, T x = U (e x)) : val L T = val M U
  scalar (c : K) : val (Layout.subsingle Plane Unit) (fun _ => c) = logBot (v c)
  tensor {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
      (L : Layout Plane X) (M : Layout Plane Y) (T : X → K) (U : Y → K) :
    val (L.prod M) (tmul T U) = val L T + val M U
  point {I J Z : Type} [Fintype I] [Finite J] [Finite Z]
      [Nonempty I] [Nonempty J] [Nonempty Z] (a : Plane) (R : Layout Plane Z)
      (f : I → J → K) (hi : ∀ i j, v (f i j) ≤ 1)
      (T : I × Z → K) (U : J × Z → K) (hu : ∀ j z, U (j,z) = ∑ i, T (i,z) * f i j) :
    val ((Layout.atom a J).prod R) U ≤ val ((Layout.atom a I).prod R) T
  blocks {X I : Type} [Finite X] [Fintype I] [Nonempty X] [Nonempty I]
      (s : Finset Plane) (L : Layout Plane X) (T : I → X → K)
      (hs : s.Nonempty) (hL : L.supp ⊆ s) (hb : Blocks s L T) :
    val L (∑ i, T i) = soft (W s) (fun i => val L (T i))

variable {X Y : Type} {W : Finset Plane → ℝ} {v : AbsoluteValue K ℝ}

theorem blocks_of_disjoint {I : Type} [Nonempty I] {s : Finset Plane}
    {L : Layout Plane X} {T : I → X → K} (h : IsBlock s L T) : Blocks s L T := by
  let C (a : Plane) (x : X) := {i | ∃ y, L.rel a x y ∧ T i y ≠ 0}
  let chooseLabel (c : Set I) := if h : c.Nonempty then h.choose else Classical.arbitrary I
  refine ⟨fun a x => chooseLabel (C a x), ?_, ?_⟩
  · intro a _ x y he
    apply congrArg chooseLabel
    ext i
    exact ⟨fun ⟨z,hz,ht⟩ => ⟨z,L.trans (L.symm he) hz,ht⟩,
      fun ⟨z,hz,ht⟩ => ⟨z,L.trans he hz,ht⟩⟩
  · intro a ha i x hx
    have hn : (C a x).Nonempty := ⟨i,x,L.refl _ _,hx⟩
    dsimp only [chooseLabel]
    rw [dite_eq_left hn]
    obtain ⟨y,hy,ht⟩ := hn.choose_spec
    exact h a ha _ _ _ _ (L.symm hy) ht hx

namespace Functional
variable (P : Functional W v)

theorem unit_prod [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → K) (a : Plane) :
    P.val ((Layout.atom a Unit).prod L) (fun x => T x.2) = P.val L T := by
  refine P.reindex _ _ (Equiv.punitProd X) ?_ _ _ (fun _ => rfl)
  ext s x y
  change (s = a → x.1 = y.1) ∧ L.rel s x.2 y.2 ↔ L.rel s x.2 y.2
  simp

theorem scalar_mul [Finite X] [Nonempty X] (L : Layout Plane X) (c : K) (T : X → K) :
    P.val L (c • T) = logBot (v c) + P.val L T := by
  rw [← P.scalar, ← P.tensor]
  symm
  refine P.reindex _ _ (Equiv.punitProd X) ?_ _ _ (fun _ => rfl)
  ext s x y
  change True ∧ L.rel s x.2 y.2 ↔ L.rel s x.2 y.2
  simp

end Functional

end
end Erdos366.Prices
