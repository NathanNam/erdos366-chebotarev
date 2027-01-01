import E59Choose
import E59Norm
namespace Erdos366.Empirical
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Erdos366.Prices.Torus
open Erdos366.Prices.Cut Erdos366.Prices.Approx NumberField
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Erdos366.Prices.Other
open Erdos366.Prices.LocalCost
open Erdos366.Prices

variable {K A X D ν : Type} [Field K] [Field A]
variable {k : ℕ} {f : X → D} {a : Plane} {L : Layout Plane X} {s : Finset Plane}
variable {T : X → MvPolynomial ν K} {h : D → Fin (k+1)}


def powered (f : X → D) (k : ℕ) (h : D → Fin (k+1)) (p : Present K X ν) :
    Present K (Fin k → X) ν where
  S := slice f k h p.S
  idx := p.idx
  formal := p.formal
  u := p.u
  mass := p.mass
  M := k*p.M
  shift_zero := p.shift_zero
  nonneg := p.nonneg

theorem slice_atOne (S : X → MvPolynomial (Option ν) K)
    (f : X → D) (k : ℕ) (h : D → Fin (k+1)) :
    atOne (slice f k h S) = slice f k h (atOne S) := by
  funext x
  unfold slice
  by_cases hx : hist (f ∘ x) = h
  · simp only [atOne_power,ite_eq_left hx]
    simp [atOne,hx]
  simp [atOne,hx]

theorem integral_slice (ht : ∀ x d, IsIntegral ℤ ((T x).coeff d))
    (f : X → D) (k : ℕ) (h : D → Fin (k+1)) :
    ∀ x d, IsIntegral ℤ ((slice f k h T x).coeff d) := by
  intro x d
  unfold slice
  split
  · exact integral_power T ht k d x
  simp only [AddMonoidAlgebra.coeff_zero]
  exact isIntegral_zero

variable [Fintype X] [Fintype D]

/-- At each point on the torus, bound the squared norm on each assignment
fiber. The weighted sum is taken using the selected empirical frequencies. -/
def fibers (f : X → D) (k : ℕ) (h : D → Fin (k+1))
    (t : ℝ) (v : InfinitePlace K) (p : Present K X ν) : Prop :=
  ∀ z : Option ν → ℂ, (∀ j, ‖z j‖ = Real.exp ((t⁻¹ • ∑ a, p.mass a • p.u a) j)) →
  ∃ b : D → ℝ, (∀ d, (∑ x ∈ Finset.univ.filter (fun x => f x = d),
    ‖MvPolynomial.eval₂ v.embedding z (p.S x)‖ ^ 2) ≤ Real.exp (2*b d)) ∧
    Real.log (Fintype.card D) / 2 + (∑ d, (h d).val / (k:ℝ) * b d) ≤ p.M

theorem admissible_slice {p : Present K X ν} {v : InfinitePlace K} {t : ℝ}
    (hk : 0 < k) (hs : atOne p.S = T) (hb : fibers f k h t v p) :
    admissible (slice f k h T) t v (powered f k h p) := by
  refine ⟨(slice_atOne p.S f k h).trans (by rw [hs]),fun z hz => ?_⟩
  obtain ⟨b,hu,hc⟩ := hb z hz
  let ev := MvPolynomial.eval₂Hom v.embedding z
  have hx := norm_slice f h (ev ∘ p.S) b hu
  rw [← slice_map] at hx
  refine hx.trans (Real.exp_le_exp.mpr ?_)
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  apply le_trans _ (mul_le_mul_of_nonneg_left hc hk'.le)
  rw [mul_add, Finset.mul_sum]
  apply le_of_eq
  congr 1
  exact Finset.sum_congr rfl fun d _ => by field_simp

end
end Erdos366.Empirical
