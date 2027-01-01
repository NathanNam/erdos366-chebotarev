import C211Tail
import A212Clear

namespace Erdos366.Prices.Other

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K Y : Type} [Field K] [NumberField K] [Fintype Y]

/-- The vector norms of Prices 2.11 on the field itself, including
the zero vector and an empty index type. -/
def placeNorm (w : Place K) (Z : Y → K) : ℝ :=
  match w with
  | .inf v => Price.archEu v Z
  | .fin v => copies v.abv Z

theorem norm_inf (w : InfinitePlace K) (Z : Y → K) :
    placeNorm (.inf w) Z = Real.sqrt (∑ y, ‖w.embedding (Z y)‖ ^ 2) := by
  simp only [placeNorm, Price.archEu, finsum_eq_sum_of_fintype, InfinitePlace.norm_embedding_eq]

omit [Fintype Y] in
theorem norm_fin_le (w : FinPlace K) (Z : Y → K) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ y, w.abv (Z y) ≤ r) : placeNorm (.fin w) Z ≤ r :=
  copies_le hr h

theorem entry_le_norm_fin (w : FinPlace K) (Z : Y → K) (y : Y) :
    w.abv (Z y) ≤ placeNorm (.fin w) Z :=
  le_copies w.abv Z y

theorem place_seminorm (w : Place K) : IsSeminorm w (placeNorm (Y := Y) w) := by
  cases w with
  | fin v => exact (isSeminorm_abv (.fin v : Place K)).copies
  | inf v =>
    refine ⟨Price.archEu_nonneg v, ?_, Price.archEu_smul v, ?_⟩
    · intro x y
      change Price.archEu v (x + y) ≤ Price.archEu v x + Price.archEu v y
      have h : v.embedding ∘ (x + y) = v.embedding ∘ x + v.embedding ∘ y := by
        funext j
        simp
      rw [← v.mk_embedding, Price.archEu_mk, Price.archEu_mk, Price.archEu_mk,
        h, WithLp.toLp_add]
      exact norm_add_le _ _
    · intro h
      exact (h (by simp)).elim

theorem place_pos (w : Place K) {Z : Y → K} (hz : Z ≠ 0) : 0 < placeNorm w Z := by
  cases w with
  | inf v => exact Price.archEu_pos v hz
  | fin v =>
    obtain ⟨y,hy⟩ := Function.ne_iff.mp hz
    exact (v.abv.pos hy).trans_le (entry_le_norm_fin v Z y)

end
end Erdos366.Prices.Other
