import R59All

namespace Erdos366.Rear
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I D K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {Z : I → Type} {B : I → Finset Plane} {k : ℕ} {h : D → Fin (k+1)}
variable {X Y : Type}
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Gauss
open Erdos366.Prices.Torus Erdos366.Prices.Other Erdos366.Prices.Laws
open Erdos366.Prices.LocalCost NumberField
local notation "Qbar" => AlgebraicClosure ℚ

variable {ν : Type} {S : D → X → MvPolynomial ν K} {i : K →+* Qbar}
variable {L : Layout Plane X} {H : Family ν Qbar} {w : ν → ℝ}
variable {e t r C : ℝ}
open Erdos366.Prices.Cut
variable [Fintype I] [Fintype D] [∀ i, Fintype (Z i)] [Fintype X]
open Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence.Arith.Gauge
variable [Nonempty D] [∀ i, Nonempty (Z i)] [NumberField K]
variable {J : Family (Option ν) Qbar} {ρ : PairLaws Qbar}
variable {R : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar}
variable {ht : 0 < t} {c : ℝ}


/-- Use a one-prime bound for integrability, then truncate every approximant
at its integrable limit. The upper bound may depend on the finite set. -/
theorem pass (hm : Marginals ρ) (i : K →+* Qbar) (uₙ : ℕ → Losses t) (f : Losses t)
    (hi : ∀ n u, Integrable (uₙ n u) (induced ρ ht u : Measure (LocalPair Qbar u t)))
    (hn : ∀ n u, ∀ᵐ q ∂(induced ρ ht u : Measure (LocalPair Qbar u t)), 0 ≤ uₙ n u q)
    (hf : ∀ u, ∀ᵐ q ∂(induced ρ ht u : Measure (LocalPair Qbar u t)), Tendsto (fun n => uₙ n u q) atTop (𝓝 (f u q)))
    (hb : ∀ U : Finset (FinPlace ℚ), ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 c) ∧
      ∀ᶠ n in atTop, wanted i ρ ht (uₙ n) U (fun _ => Finset.univ) ≤ b n) :
    Conclusion i ρ ht f c := by
  have hx (u) : Integrable (f u) (induced ρ ht u : Measure (LocalPair Qbar u t)) ∧
      ∀ᵐ q ∂(induced ρ ht u : Measure (LocalPair Qbar u t)), 0 ≤ f u q := by
    obtain ⟨b,hl,he⟩ := hb {u}
    refine limit_regular (fun n => hi n u) (fun n => hn n u) (hf u) hl ?_
    filter_upwards [he] with n hh
    rwa [← all_places hm i _ (hi n),Finset.sum_singleton] at hh
  refine conclude hm i f (fun u => (hx u).1) (fun u => (hx u).2) ?_
  intro U
  obtain ⟨b,hl,he⟩ := hb U
  let F := fun (u : FinPlace ℚ) (n : ℕ) =>
    ∫ q, min (uₙ n u q) (f u q) ∂(induced ρ ht u : Measure (LocalPair Qbar u t))
  have hc (u) : Tendsto (F u) atTop (𝓝 (∫ q, f u q ∂(induced ρ ht u : Measure (LocalPair Qbar u t)))) :=
    min_limit (fun n => hi n u) (fun n => hn n u) (hx u).1 (hx u).2 (hf u)
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum (f := F) U (fun u _ => hc u)) hl ?_
  filter_upwards [he] with n hh
  rw [← all_places hm i _ (hi n)] at hh
  refine le_trans (Finset.sum_le_sum fun u _ => ?_) hh
  exact integral_mono_ae ((hi n u).inf (hx u).1) (hi n u) (ae_of_all _ fun _ => min_le_left _ _)

end
end Erdos366.Rear
