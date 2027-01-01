import A13All
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A K I X Y : Type} [Field K] [NumberField K] [Field A]
variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {s : Finset (FinPlace K)}

variable {v : FinPlace K} {q : H.Sample i 1 v}

/-- The scale parameter moves the real evaluation continuously. -/
theorem continuous_rescale_real (q : H.Sample i 1 v) [Finite X] (L : Layout Plane X)
    (T : X → A) :
    Continuous fun t : Set.Ioi (0 : ℝ) => (rescale q (Set.mem_Ioi.mp t.property)).price.real L T := by
  simp only [rescale_real]
  exact continuous_subtype_val.mul ((q.price.continuous_real_map L T).comp
    (continuous_pi fun x => (continuous_subtype_val.inv₀
      (fun t : Set.Ioi (0 : ℝ) => (Set.mem_Ioi.mp t.property).ne')).smul continuous_const))

theorem continuous_rescale_av (q : H.Sample i 1 v) (x : A) :
    Continuous fun t : Set.Ioi (0 : ℝ) => (rescale q (Set.mem_Ioi.mp t.property)).av x := by
  simp only [rescale_av]
  exact continuous_const.rpow continuous_subtype_val (fun t => Or.inr (Set.mem_Ioi.mp t.property))

/-- Every sample, on the entire algebraic extension, even for inputs
outside the coefficient field used to obtain the law. -/
theorem dominated (q : H.Sample i 1 v) (ht : 0 < t) [Finite X] (L : Layout Plane X)
    {T : X → A} (hint : ∀ j, IsIntegral ℤ (T j)) :
    (rescale q ht).price.val L T ≤ H.val L T :=
  (rescale q ht).upper L (fun j => abv_le_one_of_isIntegral
    (rescale q ht).price.ultra (hint j))

end
end Erdos366.Prices.Laws
