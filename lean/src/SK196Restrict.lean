import SK181PairStates

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ


variable {A B : Type} [Field A] [Field B]

/-- Keep the entire variable system and restrict only the constants. -/
def restrict196 (a : Gauss.Arena Qbar B) (e : A →+* Qbar) : Gauss.Arena A B :=
  ⟨a.emb.comp e, a.var⟩

theorem evalRestrict196 (a : Gauss.Arena Qbar B) (e : A →+* Qbar)
    {ν : Type} [Finite ν] (w : ν → ℝ) :
    (restrict196 a e).eval w = (a.eval w).comp (MvPolynomial.map e) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    rw [Gauss.Arena.eval_C, RingHom.comp_apply, MvPolynomial.map_C, Gauss.Arena.eval_C]
    rfl
  intro j
  rw [Gauss.Arena.eval_X, RingHom.comp_apply, MvPolynomial.map_X, Gauss.Arena.eval_X]
  rfl

/-- Lower coefficient bounds and valuations descend to any coefficient field
embedded in Qbar. No change of labels, supports or logarithmic losses. -/
theorem good196 {a : Gauss.Arena Qbar B} {p : PriceAt B}
    (e : A →+* Qbar) (hg : Gauss.Good a p) :
    Gauss.Good (restrict196 a e) p := by
  refine ⟨?_, hg.generic, ?_⟩
  · intro ν _ w
    rw [evalRestrict196]
    exact (hg.inj w).comp (MvPolynomial.map_injective e e.injective)
  intro ν X _ _ w L s hs hL P D hD d hd
  let Q : X → MvPolynomial ν Qbar := MvPolynomial.map e ∘ P
  have hQ (x : X) : (Q x).support ⊆ D :=
    (MvPolynomial.support_map_subset e (P x)).trans (hD x)
  have he : Gauss.coeff Q d = e ∘ Gauss.coeff P d := by
    funext x
    simp only [Q, Gauss.coeff, Function.comp_apply, MvPolynomial.coeff_map]
  have hn : Gauss.coeff Q d ≠ 0 := by
    rw [he]
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hd
    exact Function.ne_iff.mpr ⟨x, (map_ne_zero_iff e e.injective).mpr hx⟩
  have hh := hg.lower w hs hL hQ hn
  rw [he] at hh
  rw [evalRestrict196]
  exact hh

/-- The original bound at all embeddings also holds after embedding
the tensor entries into Qbar. -/
theorem arch196 {K X : Type} [Field K] [Fintype X]
    {i : K →+* A} {T : X → A} {M : (K →+* ℂ) → ℝ}
    (e : A →+* Qbar) (h : Gauss.Arch i T M) :
    Gauss.Arch (e.comp i) (e ∘ T) M :=
  fun σ => h (σ.comp e)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.restrict196
#print axioms Erdos366.Skeleton.Neutral.evalRestrict196
#print axioms Erdos366.Skeleton.Neutral.good196
#print axioms Erdos366.Skeleton.Neutral.arch196
