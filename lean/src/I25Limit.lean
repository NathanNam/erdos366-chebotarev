import OAI.NumberTheory.Beal.Gauss.Lift
import OAI.NumberTheory.Beal.Gauss.Limit

namespace Erdos366.Prices.Interp
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- A bounded family of good prices has a good pointwise ultralimit.
The bound can depend on each input and need only hold eventually.
Adapted from the compactness argument of OAI Beal/Gauss/Box.lean. -/
theorem good_limit {A B : Type} {I : Type*} [Field A] [Field B] {a : Arena A B}
    (u : Ultrafilter I) (p : I → PriceAt B) (h : ∀ i, Good a (p i))
    (hbdd : ∀ x, ∃ b, ∀ᶠ i in u, (p i).av x ≤ b) :
    ∃ q : PriceAt B, Good a q ∧
      (∀ y, Tendsto (fun i => (p i).av y) u (𝓝 (q.av y))) ∧
      ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → B),
        Tendsto (fun i => (p i).price.real L T) u (𝓝 (q.price.real L T)) := by
  have m : Price.Model (u : Filter I) (fun _ => @id B) := by constructor <;> simp
  obtain ⟨v,Q,hv,hQ⟩ := price_limit m hbdd (fun i => (p i).price)
  have gen (r : ℝ) (n : ℕ) : v (a.var r n) = Real.exp (-r) :=
    tendsto_nhds_unique_of_eventuallyEq (hv _) tendsto_const_nhds
      (Eventually.of_forall (fun i => (h i).generic r n))
  let q : PriceAt B := ⟨v,Q,fun x hx => ⟨a.var (-Real.log x) 0,
    by rw [gen,neg_neg,Real.exp_log hx]⟩⟩
  obtain ⟨i₀,_⟩ := (u : Filter I).eventually_true.exists
  refine ⟨q,⟨(h i₀).inj,gen,?_⟩,hv,hQ.real m⟩
  intro ν X _ _ w L s hs hL T D hD d hd
  exact le_of_tendsto_of_tendsto' ((hQ.real m L _).sub_const _)
    ((hQ.real m L _).add_const _) (fun i => (h i).lower w hs hL hD hd)

end
end Erdos366.Prices.Interp
