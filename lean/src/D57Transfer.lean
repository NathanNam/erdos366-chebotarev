import D57Tube
import D57Score
import D57Box
namespace Erdos366.Score
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

open Filter Topology
open Erdos366.Hermite

/-- A uniform tolerance for the true score, without any restriction on the
number of phases or symbols. Both matrices must be symmetric. -/
theorem score_tolerance (c : ℝ) {K : Set (Point n)} (hc : IsCompact K)
    (hk : ∀ p ∈ K, ‖p.1‖ < 1) {d : ℝ} (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ K, p.1.IsSymm → ∀ (y : n → ℂ) (Z : Matrix n n ℂ), Z.IsSymm →
      ‖residual c p y Z‖ < ε → ‖secondScale c Z‖ < 1 ∧
      |Q (secondScale c Z) (firstScale c y) / 2 - Q p.1 p.2 / 2| < d := by
  let A := fun p : Point n => aux p.1 p.2 / 2
  have hA : ∀ p : Point n, ‖p.1‖ < 1 → ContinuousAt A p := by
    rintro ⟨X,W⟩ h
    exact (aux_at (X := X) (W := W) h).div_const 2
  obtain ⟨ε,he,h⟩ := tube c A hA hc hk hd
  refine ⟨ε,he,?_⟩
  intro p hp hs y Z hZ hx
  have h' := h p hp _ hx
  rw [perturb_residual] at h'
  have hn : ‖secondScale c Z‖ < 1 := h'.1
  have hs' : (secondScale c Z).IsSymm := hZ.smul _
  rw [← aux_eq hs' hn, ← aux_eq hs (hk p hp)]
  exact h'

variable [Fintype ι] (ρ : ι → ℝ) (T : Matrix n n ℂ)
  (bs : List (Link ι n)) (e : n → ι) (μ : ℕ → n → ℂ) (c : ℝ)


def Transfers (H₀ d ε : ℝ) : Prop :=
  ∀ z ∈ disk ρ, ∀ a u, Inputs H₀ a u bs.length →
    ∀ (y : n → ℂ) (Z : Matrix n n ℂ), Z.IsSymm →
    Near ρ T bs e μ c ε z a u y Z →
    let t := state ρ T bs e μ z a u
    ‖secondScale c Z‖ < 1 ∧
      |Q (secondScale c Z) (firstScale c y) / 2 - Q t.X t.W / 2| < d

/-- Spectral 4493–4505, the score part. Use the compact family of all
centered targets and measure errors precisely as in Head.Near. -/
theorem transfer (ha : Aligned ρ T bs) {H₀ d : ℝ} (h : 0 ≤ H₀) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ Transfers ρ T bs e μ c H₀ d ε := by
  obtain ⟨K,hc,hk,hmem⟩ := box ρ T bs e μ ha h
  obtain ⟨ε,he,ht⟩ := score_tolerance c hc hk hd
  refine ⟨ε,he,?_⟩
  intro z hz a u hi y Z hs hn t
  exact ht (t.X,t.W) (hmem z hz a u hi) (state_good ρ T bs e μ hz a u).1 y Z hs
    (residual_small c he hn.1 hn.2)
end
end Erdos366.Score
