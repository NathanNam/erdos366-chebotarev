import N57Cost
import N57Product
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
variable {ι E n S : Type} [Fintype n] [DecidableEq n]
variable [DecidableEq ι] [Fintype ι] [Fintype S]
variable (L : Matrix n n ℂ) (k : n → ι) (ds : S → List (CostNode ι E n))
    (r : E → Matrix n n ℂ)

def rmean {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ a, f a

theorem mean_real {α : Type} [Fintype α] (f : α → ℂ) :
    (mean f).re = rmean (fun a => (f a).re) := by
  rw [mean,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_sum]
  rfl

def Bsum (ds : S → List (CostNode ι E n)) : ℝ :=
  rmean (fun s => (totalCost (ds s)).re) / 2

def response {α : Type} [Fintype α] (v : α → ℂ) (z : E) : ℂ :=
  mean (fun s => prodMean v (noisyScore L k (nodes (ds s)) r z))

def energy (z : E) (s : S) (x : ι → ℂ) : ℝ :=
  let t := target (L *ᵥ (x ∘ k)) (loadNodes (nodes (ds s)) x) r z
  Q t.X t.W

def average {α : Type} [Fintype α] (v : α → ℂ) (z : E) : ℝ :=
  rmean (fun s => rmean (fun a : ι → α => energy L k ds r z s (v ∘ a)))

def BoundaryAt (ds : S → List (CostNode ι E n)) (r : E → Matrix n n ℂ) (z : E) : Prop :=
  (∀ s, ∀ d ∈ nodes (ds s), (d.node.rot z)ᴴ * d.node.rot z = 1) ∧ (r z)ᴴ * r z = 1

theorem response_real {α : Type} [Fintype α] (v : α → ℂ) {z : E} (hz : BoundaryAt ds r z) :
    (response L k ds r v z).re = average L k ds r v z := by
  simp only [response,prodMean,mean_real,average,energy,
    fun s => score_boundary L k (nodes (ds s)) r z (hz.1 s) hz.2]

variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (D : Set E)
variable (hd : ∀ z ∈ D, ∀ s, ∀ d ∈ nodes (ds s), Admissible d.node.rot z)
    (hr : ∀ z ∈ D, Admissible r z)

def correction (z : E) : ℂ :=
  response L k ds r fourth z - response L k ds r fourth 0

omit [NormedSpace ℂ E] in
theorem correction_zero : correction L k ds r 0 = 0 := sub_self _

theorem analytic_mean {α : Type} [Fintype α] (f : α → E → ℂ)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) D) :
    AnalyticOnNhd ℂ (fun z => mean (fun i => f i z)) D := by
  intro z hz
  exact analyticAt_const.mul (Finset.univ.analyticAt_fun_sum (f := f) (fun i _ => hf i z hz))

include hd hr in
theorem correction_analytic : AnalyticOnNhd ℂ (correction L k ds r) D := by
  have he : AnalyticOnNhd ℂ (response L k ds r fourth) D := by
    apply analytic_mean D (fun s z => prodMean fourth (noisyScore L k (nodes (ds s)) r z))
    intro s
    apply analytic_mean D (fun (a : ι → Fin 4) z => noisyScore L k (nodes (ds s)) r z (fourth ∘ a))
    exact fun _ => score_analytic _ _ _ _ _ (fun z hz => hd z hz s) hr _
  exact fun z hz => (he z hz).sub analyticAt_const

end
end Erdos366.Noise
