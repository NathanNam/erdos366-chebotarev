import N57Rate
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
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (D : Set E)
variable (hd : ∀ z ∈ D, ∀ s, ∀ d ∈ nodes (ds s), Admissible d.node.rot z)
    (hr : ∀ z ∈ D, Admissible r z)

variable [Nonempty S]
include hd hr

/-- Fixed signal assignments. The correction and a single majorant work for
all b ≥ 2, all extensions and all phases on the distinguished boundary. -/
theorem finite_average (hk : Function.Injective k) (ho : ∀ s, ∀ d ∈ nodes (ds s), d.node.rot 0 = 0)
    (hD : IsCompact D) :
    AnalyticOnNhd ℂ (correction L k ds r) D ∧ correction L k ds r 0 = 0 ∧
    (∀ z, BoundaryAt ds r z → average L k ds r fourth z = predicted L k ds r z) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ b : ℕ, 2 ≤ b → ∀ z ∈ D, BoundaryAt ds r z →
        ∀ {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] (p : P → Nat.Primes)
          {K : Type} [Field K] (σ : K →+* ℂ) (w : P → K),
          (∀ i, IsPrimitiveRoot (w i) (gridSize b (p i) - 1)) →
          |average L k ds r (alphabet (gridSize b ∘ p) (fun i => σ (w i))) z -
            predicted L k ds r z| ≤ 2*M*Fintype.card ι / (b : ℝ)^2 := by
  obtain ⟨M,hM,hm⟩ := family_grid_bound L k ds r D hd hr hD
  refine ⟨correction_analytic _ _ _ _ _ hd hr,correction_zero _ _ _ _,
    fun _ hz => reference L k ds r hk ho hz,M,hM,?_⟩
  intro b hb z hz hu P _ _ _ p K _ σ w hw
  exact alphabet_rate L k ds r hk ho hu (hm z hz) hb p σ w hw

open Filter Topology

/-- The uniform little-o statement of Spectral 4314–4322. -/
theorem uniform_average (hk : Function.Injective k) (ho : ∀ s, ∀ d ∈ nodes (ds s), d.node.rot 0 = 0)
    (hD : IsCompact D)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ z ∈ D, BoundaryAt ds r z →
        ∀ {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] (p : P → Nat.Primes)
          {K : Type} [Field K] (σ : K →+* ℂ) (w : P → K),
          (∀ i, IsPrimitiveRoot (w i) (gridSize b (p i) - 1)) →
          |average L k ds r (alphabet (gridSize b ∘ p) (fun i => σ (w i))) z -
            predicted L k ds r z| < ε := by
  obtain ⟨_,_,_,M,_,hm⟩ := finite_average L k ds r D hd hr hk ho hD
  have ht : Tendsto (fun b : ℕ => (b : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have he := (ht.const_div_atTop (2*M*Fintype.card ι)).eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop 2,he] with b hb he'
  intro z hz hu P _ _ _ p K _ σ w hw
  exact lt_of_le_of_lt (hm b hb z hz hu p σ w hw) he'

end
end Erdos366.Noise
