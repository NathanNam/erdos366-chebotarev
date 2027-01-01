import A212Apply

namespace Erdos366.Prices.Approx
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Filter NumberField Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K]

/-- If X is integral and d clears the local corrections, d*m clears
the single corrected vector. W may be any lattice of integral vectors. -/
theorem clear_corrected {V : Type*} [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (W : Submodule (𝓞 K) V)
    {B : Finset (Place K)} {c : Place K → K} {z : Place K → 𝓞 K} {m : ℕ}
    (hm : 0 < m) (hc : ∀ v ∈ B, c v = (z v : K) / (m : K))
    (d : ℕ) (X : V) (Y : Place K → V) (hX : X ∈ W)
    (hY : ∀ v ∈ B, (d : K) • Y v ∈ W) :
    ((d * m : ℕ) : K) • corrected B c X Y ∈ W := by
  rw [corrected, smul_sub, Finset.smul_sum]
  apply W.sub_mem
  · simpa only [Nat.cast_smul_eq_nsmul] using W.smul_mem ((d*m : ℕ) : 𝓞 K) hX
  · refine W.sum_mem (fun v hv => ?_)
    have h : ((d * m : ℕ) : K) * c v = (z v : K) * d := by
      rw [hc v hv, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'),
        mul_comm]
    rw [smul_smul, h, mul_smul, RingOfIntegers.coe_eq_algebraMap,
      IsScalarTower.algebraMap_smul]
    exact W.smul_mem _ (hY v hv)

end
end Erdos366.Prices.Approx
