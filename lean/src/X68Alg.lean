import X68AlgLocal

namespace Erdos366.Scale
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open NumberField
open Erdos366.Columns Erdos366.Jets Erdos366.Action Erdos366.Cyclic
open Erdos366.Rho Erdos366.Sep Erdos366.Frob Erdos366.Tile
variable {E : Type} [Field E] [NumberField E] {ℓ j L : ℕ}
variable {q : Nat.Primes} (G : Fontaine.Branch q E)
variable [IsGalois ℚ E] {z : Tilt q}

/-- The two exponents of Theorem 6.8(ii), for any global integral lift
of exact local order ℓ. No auxiliary projection to a tensor component. -/
theorem sandwich (hr : ‖(actual 0 G).e (cutoff q ((prism q).R E) z)‖ = radius G)
    (y : 𝓞 E) (hy : ‖G y‖ = radius G ^ ℓ) (hj : 1 ≤ j) :
    (cutoff q ((prism q).R E) z) ^ (ℓ+j-1) ∈
      Ideal.span ({rightO q y,monomial q G j} : Set ((prism q).R E)) ∧
    rightO q y ∈ Ideal.span ({(cutoff q ((prism q).R E) z) ^ (ℓ+1-j),monomial q G j} :
      Set ((prism q).R E)) := by
  obtain ⟨π,hπ⟩ := radius_witness G
  have hπ' : ‖G ((π^ℓ : 𝓞 E) : E)‖ = radius G ^ ℓ := by
    rw [RingOfIntegers.coe_eq_algebraMap,map_pow,map_pow,norm_pow,
      ← RingOfIntegers.coe_eq_algebraMap,hπ]
  have hv := divide_at G j (π^ℓ) y (exact_order_of_norm G _ hπ').1 hy
  have hu := divide_at G j y (π^ℓ) (exact_order_of_norm G _ hy).1 hπ'
  rw [map_pow] at hv hu
  let C := cutoff q ((prism q).R E) z
  have he : ‖(actual 0 G).e C‖ = ‖(actual 0 G).e (rightO q π)‖ := by
    rw [evaluated,hπ]
    exact hr
  constructor
  · exact span_chain (span_power (compare_eval (actual 0 G) C (rightO q π) he.le)
      (show ℓ + j ≤ (ℓ+j-1)+1 by omega)) hv
  · refine span_chain hu ?_
    by_cases h : ℓ+1 ≤ j
    · rw [Nat.sub_eq_zero_of_le h,pow_zero]
      exact Ideal.mem_span_pair.mpr ⟨(rightO q π)^ℓ,0,by rw [zero_mul,add_zero,mul_one]⟩
    exact span_power (compare_eval (actual 0 G) (rightO q π) C he.ge)
      (show (ℓ+1-j) + j ≤ ℓ+1 by omega)

end
end Erdos366.Scale
