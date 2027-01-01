import E59At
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

variable {K A X D ν : Type} [Field K] [Field A]
variable {k : ℕ} {f : X → D} {a : Plane} {L : Layout Plane X} {s : Finset Plane}
variable {T : X → MvPolynomial ν K} {h : D → Fin (k+1)}
variable [Fintype X] {i : K →+* A} {H : Family ν A} {J : Family (Option ν) A}
variable {w : ν → ℝ} {e t : ℝ}


def liftPoly (i : K →+* A) (T : X → MvPolynomial ν K) : X → RatFunField ν A :=
  insertPoly ∘ (MvPolynomial.map i ∘ T)

omit [Fintype X] in
theorem lifted_zero (i : K →+* A) (T : X → MvPolynomial ν K) :
    liftPoly i T = 0 ↔ T = 0 := by
  have hi := IsFractionRing.injective (MvPolynomial ν A) (RatFunField ν A)
  constructor
  · intro he
    by_contra hn
    apply Erdos366.Prices.Torus.map_ne_zero i i.injective hn
    funext x
    apply hi
    rw [Pi.zero_apply,map_zero]
    exact congrFun he x
  rintro rfl
  funext x
  simp [liftPoly]

omit [Fintype X] in
theorem lift_slice (i : K →+* A) (T : X → MvPolynomial ν K)
    (f : X → D) (k : ℕ) (h : D → Fin (k+1)) :
    liftPoly i (slice f k h T) = slice f k h (liftPoly i T) := by
  unfold liftPoly
  rw [slice_map, slice_map]

def value (i : K →+* A) (H : Family ν A) (L : Layout Plane X)
    (T : X → MvPolynomial ν K) (w : ν → ℝ) : ℝ :=
  polyValue H L (MvPolynomial.map i ∘ T) w

theorem slice_le (hf : L.At a f) (hn : T ≠ 0) (hs : slice f k h T ≠ 0)
    (i : K →+* A) (H : Family ν A) (w : ν → ℝ) :
    value i H (L.pow k) (slice f k h T) w ≤ k * value i H L T w := by
  have hx := mt (lifted_zero i T).mp hn
  have hy := mt (lifted_zero i _).mp hs
  have hu : tpow (liftPoly i T) k ≠ 0 := by
    obtain ⟨x,hx'⟩ := Function.ne_iff.mp hx
    change liftPoly i T x ≠ 0 at hx'
    exact Function.ne_iff.mpr ⟨fun _ => x,by simp [hx']⟩
  have hc := project_le (H.price w) hf k h (liftPoly i T)
  rw [← lift_slice] at hc
  rw [FlexPrice.val_eq_real _ _ hy, FlexPrice.val_eq_real _ _ hu,real_tpow _ _ hx,
    WithBot.coe_le_coe] at hc
  exact hc

end
end Erdos366.Empirical
