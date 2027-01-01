import B211Control

namespace Erdos366.Prices.Other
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

variable {K X ν Y I : Type} [Field K] [NumberField K]
variable {n D a : ℕ} {t δ E F : ℝ}

/-- Entrywise integral vectors form the lattice to which the earlier
simultaneous denominator clearing theorem applies. -/
def integers (Y K : Type) [Field K] [NumberField K] : Submodule (𝓞 K) (Y → K) where
  carrier := {p | ∀ y, IsIntegral ℤ (p y)}
  zero_mem' := fun _ => isIntegral_zero
  add_mem' := fun hx hy y => (hx y).add (hy y)
  smul_mem' := by
    intro c p hp y
    change IsIntegral ℤ (c • p y)
    rw [← IsScalarTower.algebraMap_smul K c (p y), smul_eq_mul]
    exact c.property.mul (hp y)

variable [Fintype Y]

theorem clear_all {m : ℕ} {z : Place K → 𝓞 K} {c : Place K → K}
    (hm : 0 < m) (hc : ∀ v ∈ infinity K, c v = (z v : K) / (m : K))
    {V : Y → K} (hi : ∀ y, IsIntegral ℤ (V y))
    {Z : Place K → Y → K} (hz : Allowed a n F Z) :
    ∀ y, IsIntegral ℤ (((a^n*m : ℕ) : K) * corrected (infinity K) c V Z y) := by
  have hh : ∀ v ∈ infinity K, ((a^n : ℕ) : K) • Z v ∈ integers Y K := by
    intro v hv y
    change IsIntegral ℤ (((a^n : ℕ) : K) * Z v y)
    rw [Nat.cast_pow]
    exact (hz v hv).1 y
  exact clear_corrected (integers Y K) hm hc (a^n) V Z hi hh

omit [Fintype Y] in
theorem integral_unit (w : FinPlace K) {V : Y → K} (hi : ∀ y, IsIntegral ℤ (V y)) :
    placeNorm (.fin w) V ≤ 1 :=
  norm_fin_le w _ zero_le_one (fun y => w.abv_le_one ⟨_, hi y⟩)


end
end Erdos366.Prices.Other
