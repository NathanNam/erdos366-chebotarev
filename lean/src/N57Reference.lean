import N57Family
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

variable [Nonempty S] [NormedAddCommGroup E]

theorem base_value (hk : Function.Injective k) (ho : ∀ s, ∀ d ∈ nodes (ds s), d.node.rot 0 = 0) :
    (response L k ds r fourth 0).re = (Lᴴ * L).trace.re + 2 * Bsum ds := by
  simp only [response,fun s => cost_zero L k hk (ds s) r (ho s)]
  rw [mean_add,mean_const,Complex.add_re,mean_real,Bsum]
  ring

/-- The analogue of the average at Spectral 4305–4312 using the fixed
fourth-root product law. Only the increments are evaluated at zero. -/
theorem reference (hk : Function.Injective k) (ho : ∀ s, ∀ d ∈ nodes (ds s), d.node.rot 0 = 0)
    {z : E} (hz : BoundaryAt ds r z) :
    average L k ds r fourth z =
      (Lᴴ * L).trace.re + 2 * Bsum ds + (correction L k ds r z).re := by
  rw [← response_real _ _ _ _ _ hz,correction,Complex.sub_re,base_value _ _ _ _ hk ho]
  ring

variable [NormedSpace ℂ E]
variable (D : Set E)
variable (hd : ∀ z ∈ D, ∀ s, ∀ d ∈ nodes (ds s), Admissible d.node.rot z)
    (hr : ∀ z ∈ D, Admissible r z)

omit [Nonempty S] [DecidableEq ι] in
include hd hr in
theorem family_grid_bound (hD : IsCompact D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ D, ∀ s, ∀ a : ι → Fin 4,
      ‖noisyScore L k (nodes (ds s)) r z (fourth ∘ a)‖ ≤ M := by
  have h (s : S) := score_grid_bound L k (nodes (ds s)) r D hD
    (fun z hz => hd z hz s) hr
  choose C _ hc using h
  obtain ⟨M,hM⟩ := Finite.bddAbove_range C
  refine ⟨max 0 M, le_max_left _ _, fun z hz s a => ?_⟩
  exact (hc s z hz a).trans ((hM (Set.mem_range_self s)).trans (le_max_right _ _))

end
end Erdos366.Noise
