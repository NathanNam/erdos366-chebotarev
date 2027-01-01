import N57Reference
import N57GridPrime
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

variable [Nonempty S]

theorem response_rate {z : E} {M : ℝ}
    (hm : ∀ s, ∀ a : ι → Fin 4, ‖noisyScore L k (nodes (ds s)) r z (fourth ∘ a)‖ ≤ M)
    {α : Type} [Fintype α] [Nonempty α] {v : α → ℂ} {δ : ℝ} {b : ℕ}
    (hv : Moments v δ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hb : δ ≤ 1 / (b : ℝ)^2) :
    ‖response L k ds r v z - response L k ds r fourth z‖ ≤
      2*M*Fintype.card ι / (b : ℝ)^2 := by
  unfold response
  rw [← mean_sub]
  exact mean_norm_le _ (fun s => product_rate hv h0 h1
    (separate_score L k (nodes (ds s)) r z) (hm s) hb)

variable [NormedAddCommGroup E]

def predicted (z : E) : ℝ :=
  (Lᴴ * L).trace.re + 2 * Bsum ds + (correction L k ds r z).re

theorem alphabet_rate (hk : Function.Injective k) (ho : ∀ s, ∀ d ∈ nodes (ds s), d.node.rot 0 = 0)
    {z : E} (hz : BoundaryAt ds r z) {M : ℝ}
    (hm : ∀ s, ∀ a : ι → Fin 4, ‖noisyScore L k (nodes (ds s)) r z (fourth ∘ a)‖ ≤ M)
    {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {K : Type} [Field K]
    {b : ℕ} (hb : 2 ≤ b) (p : P → Nat.Primes) (σ : K →+* ℂ) (w : P → K)
    (hw : ∀ i, IsPrimitiveRoot (w i) (gridSize b (p i) - 1)) :
    |average L k ds r (alphabet (gridSize b ∘ p) (fun i => σ (w i))) z -
      predicted L k ds r z| ≤ 2*M*Fintype.card ι / (b : ℝ)^2 := by
  obtain ⟨hv,h0,h1,hb'⟩ := prime_embedded σ hb p hw
  rw [predicted,← reference L k ds r hk ho hz,
    ← response_real L k ds r _ hz,← response_real L k ds r fourth hz,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (response_rate L k ds r hm hv h0 h1 hb')

end
end Erdos366.Noise
