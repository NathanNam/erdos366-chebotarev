import OAI.NumberTheory.Transcendence.Arith.Place.Defs

namespace Erdos366.Tile
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Set Filter NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open OAI.NumberTheory.Transcendence.Arith WithZero
open scoped Topology

variable {E : Type} [Field E] [NumberField E] (w : FinPlace E)
local notation "A" => w.adicCompletionIntegers E
local notation "F" => w.adicCompletion E

theorem map_local_eq (x : 𝓞 E) :
    algebraMap A F (algebraMap (𝓞 E) A x) = ((algebraMap (𝓞 E) E x : E) : F) := rfl

/-- Use a global element with valuation exactly one step below a unit. -/
theorem uniformizer_exists :
    ∃ u : A, Valued.v (algebraMap A F u) = exp (-1 : ℤ) := by
  obtain ⟨x,hx⟩ := w.intValuation_exists_uniformizer
  refine ⟨algebraMap (𝓞 E) A x,?_⟩
  rw [map_local_eq,valuedAdicCompletion_eq_valuation',
    valuation_of_algebraMap,hx]

theorem local_pow (u : A) (hu : Valued.v (algebraMap A F u) = exp (-1 : ℤ))
    (j : ℕ) (x : A) :
    x ∈ Ideal.span ({u^j} : Set A) ↔
      Valued.v (algebraMap A F x) ≤ exp (-(j:ℤ)) := by
  rw [Ideal.mem_span_singleton,(adicCompletionIntegers.integers E w).dvd_iff_le,
    map_pow,map_pow,hu,← exp_nsmul]
  simp

theorem map_local_pow (u : A) (hu : Valued.v (algebraMap A F u) = exp (-1 : ℤ))
    (j : ℕ) (x : 𝓞 E) :
    algebraMap (𝓞 E) A x ∈ Ideal.span ({u^j} : Set A) ↔ x ∈ w.asIdeal ^ j := by
  rw [local_pow w u hu,map_local_eq,valuedAdicCompletion_eq_valuation',
    valuation_of_algebraMap,intValuation_le_pow_iff_mem]

end
end Erdos366.Tile
