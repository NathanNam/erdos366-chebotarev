import N57Run
import N57Mean
namespace Erdos366.Noise
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {ι E n : Type} [Fintype n] [DecidableEq n]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (L : Matrix n n ℂ) (k : n → ι) (ds : List (NoisyNode ι E n))
    (r : E → Matrix n n ℂ) (D : Set E)

theorem score_analytic (hd : ∀ z ∈ D, ∀ d ∈ ds, Admissible d.node.rot z)
    (hr : ∀ z ∈ D, Admissible r z) (x : ι → ℂ) :
    AnalyticOnNhd ℂ (fun z => noisyScore L k ds r z x) D := by
  intro z hz
  have hl := load_rot ds (P := fun a => Admissible a z) (hd z hz) x
  have ha := target_regular (L *ᵥ (x ∘ k)) hl (hr z hz)
  exact analyticAt_const.add ha.2.2.2.2

/-- The bound is chosen over a fixed fourth-root grid and compact phase set.
No growing family of alphabets enters the choice. -/
theorem score_grid_bound [Finite ι] (hD : IsCompact D)
    (hd : ∀ z ∈ D, ∀ d ∈ ds, Admissible d.node.rot z)
    (hr : ∀ z ∈ D, Admissible r z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ D, ∀ a : ι → Fin 4,
      ‖noisyScore L k ds r z (fourth ∘ a)‖ ≤ M := by
  have hb (a : ι → Fin 4) := hD.exists_bound_of_continuousOn
    (score_analytic L k ds r D hd hr (fourth ∘ a)).continuousOn
  choose C hc using hb
  obtain ⟨M,hM⟩ := Finite.bddAbove_range C
  refine ⟨max 0 M, le_max_left _ _, fun z hz a => ?_⟩
  exact (hc a z hz).trans ((hM (Set.mem_range_self a)).trans (le_max_right _ _))

end
end Erdos366.Noise
