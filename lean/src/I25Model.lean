import I25Estimate
import OAI.NumberTheory.Beal.Gauss.Limit
import Mathlib.Order.Filter.FilterProduct

/- This general lemma is the model_fraction argument from the bundled
OAI/NumberTheory/Beal/Gauss/Extend.lean lines 18–52. It is used here
with finite-variable projections instead of evaluation at local units. -/
namespace Erdos366.Prices.Interp
open Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis
noncomputable section
set_option autoImplicit false
variable {A B : Type} [Field A] [Field B]

/-- Compose a ring model with passage to fractions. -/
theorem field_model {I R : Type} [CommRing R] [IsDomain R]
    [Algebra R B] [IsFractionRing R B]
    (u : Ultrafilter I) (eval : I → R →+* A)
    (h : ∀ r, r ≠ 0 → ∀ᶠ i in u, eval i r ≠ 0) :
    ∃ φ : I → B → A, Price.Model u φ ∧
      ∀ r, ∀ᶠ i in u, φ i (algebraMap R B r) = eval i r := by
  let e : R →+* Germ (u : Filter I) A := {
    toFun r := ↑(fun i => eval i r)
    map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun i => map_one _)
    map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun i => map_zero _)
    map_add' r s := Germ.coe_eq.mpr (Eventually.of_forall fun i => map_add _ _ _)
    map_mul' r s := Germ.coe_eq.mpr (Eventually.of_forall fun i => map_mul _ _ _)
  }
  have ie : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro r eq
    by_contra ne
    have hz : ∀ᶠ i in u, eval i r = 0 := Germ.coe_eq.mp eq
    obtain ⟨i, h1,h2⟩ := ((h _ ne).and hz).exists
    exact h1 h2
  let k : B →+* Germ (u : Filter I) A := IsFractionRing.lift ie
  have hrep (g : Germ (u : Filter I) A) : ∃ x : I → A, ↑x = g := by
    exact Germ.inductionOn g (fun x => ⟨x,rfl⟩)
  choose rep hr using fun b => hrep (k b)
  refine ⟨fun i b => rep b i, ⟨?_,?_,?_,?_⟩,?_⟩
  · exact Germ.coe_eq.mp ((hr _).trans (map_zero _))
  · exact Germ.coe_eq.mp ((hr _).trans (map_one _))
  · intro x y
    exact Germ.coe_eq.mp (show ((rep (x+y) : I → A) : Germ (u : Filter I) A) = ↑(rep x + rep y) by
      rw [Germ.coe_add,hr,hr,hr,map_add])
  · intro x y
    exact Germ.coe_eq.mp (show ((rep (x*y) : I → A) : Germ (u : Filter I) A) = ↑(rep x * rep y) by
      rw [Germ.coe_mul,hr,hr,hr,map_mul])
  · intro r
    exact Germ.coe_eq.mp ((hr _).trans (IsFractionRing.lift_algebraMap ie r))


end
end Erdos366.Prices.Interp
