import N57CostData
import N57Trace
namespace Erdos366.Noise
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {ι E n : Type} [Fintype n] [DecidableEq n]

theorem tail_diagonal (p : n → ℝ) (hp : ∀ i, 0 ≤ p i) :
    let L := diagonal (fun i => (Real.sqrt (p i) : ℂ))
    (Lᴴ * L).trace = ∑ i, (p i : ℂ) := by
  intro L
  rw [show L = diagonal (fun i => (Real.sqrt (p i) : ℂ)) from rfl,
    diagonal_conjTranspose,diagonal_mul_diagonal,trace_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.star_apply,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    Real.mul_self_sqrt (hp i)]
variable [DecidableEq ι] [Fintype ι]

theorem cost_split (f g : (ι → ℂ) → ℂ) :
    prodMean fourth (fun x => f x + g x) = prodMean fourth f + prodMean fourth g :=
  mean_add (fun x : ι → Fin 4 => f (fourth ∘ x)) (fun x => g (fourth ∘ x))

theorem average_constants (ds : List (CostNode ι E n)) :
    prodMean fourth (fun x => constants (loadNodes (nodes ds) x)) = totalCost ds := by
  induction ds with
  | nil => simp only [nodes,List.map_nil,loadNodes,prodMean,constants,mean_const,totalCost]
  | cons d l ih =>
    simp only [cost_cons]
    rw [cost_split,ih,trace_node d.G d.K d.a d.inj,totalCost]

/-- Spectral 4290–4312 at zero phase, before taking real parts.
This is the tail and increment expression, not the score at the origin. -/
theorem cost_zero [NormedAddCommGroup E] (L : Matrix n n ℂ) (k : n → ι)
    (hk : Function.Injective k) (ds : List (CostNode ι E n)) (r : E → Matrix n n ℂ)
    (hd : ∀ d ∈ nodes ds, d.node.rot 0 = 0) :
    prodMean fourth (noisyScore L k (nodes ds) r 0) = (Lᴴ * L).trace + totalCost ds := by
  rw [funext (score_origin L k ds r hd),cost_split,trace_tail L hk,average_constants]

end
end Erdos366.Noise
