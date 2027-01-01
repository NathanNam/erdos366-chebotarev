import SK140Rows
import OAI.NumberTheory.Transcendence.Arith.Gauge.Minkowski
import OAI.NumberTheory.Transcendence.Arith.Place.Value

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Global366 Global366.SlotEnergy Erdos366.Skeleton.ShortRows
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}

/-- Prescribed pole allowance, with zero contribution at infinity. -/
def scalarCost183 (q : FinPlace E → ℕ) : Place E → ℝ
  | .inf _ => 0
  | .fin v => (q v : ℝ) * Real.log v.resPrime.val

/-- Use exactly the normalized logarithm at every finite place. No
rounding is required, even at ramified places. -/
theorem scalarMean183 (q : FinPlace E → ℕ) (H : ℝ) {M : ℝ}
    (hm : HasMean (scalarCost183 q) M)
    (hbig : |Real.log (discr E)| / Module.finrank ℚ E + 1 < H + M) :
    ∃ a : E, a ≠ 0 ∧ (∀ v : FinPlace E, v.abv a ≤ (v.resPrime.val : ℝ) ^ (q v)) ∧
      ∀ τ : E →ₐ[ℚ] ℂ, ‖τ a‖ ≤ Real.exp H := by
  have h := (hasMean_arch H).add hm
  have hp (v : FinPlace E) : 0 < (v.resPrime.val : ℝ) := by
    exact_mod_cast v.resPrime.prop.pos
  have he (v : Place E) (hv : ¬v.IsInf) :
      ∃ a : E, v.abv a = Real.exp (arch v H + scalarCost183 q v) := by
    rcases v with w | w
    · exact (hv rfl).elim
    · refine ⟨((w.resPrime.val : E) ^ (q w))⁻¹, ?_⟩
      rw [Place.abv_fin, map_inv₀, map_pow, w.abv_resPrime, inv_pow, inv_inv,
        arch_eq_zero hv, zero_add, scalarCost183, Real.exp_nat_mul, Real.exp_log (hp w)]
  obtain ⟨a,ha,hv⟩ := exists_small_scalar h.light he (by rw [h.eq]; exact hbig)
  refine ⟨a,ha,fun v => ?_,fun τ => ?_⟩
  · have h₁ := hv (.fin v)
    rw [arch_eq_zero (by simp), zero_add, scalarCost183, Real.exp_nat_mul,
      Real.exp_log (hp v)] at h₁
    exact h₁
  · have h₂ := hv (.inf (InfinitePlace.mk τ.toRingHom))
    rw [arch_eq (by simp), scalarCost183, add_zero] at h₂
    exact h₂

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scalarCost183
#print axioms Erdos366.Skeleton.Neutral.scalarMean183
