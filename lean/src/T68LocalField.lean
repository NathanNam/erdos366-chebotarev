import T68LocalVal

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

/-- Approximate a point in the completion by an element of the field
with a prescribed valuation of the error. -/
theorem local_approx_field (x : A) (j : ℕ) :
    ∃ y : E, Valued.v ((y : F) - algebraMap A F x) < exp (-(j:ℤ)) := by
  obtain ⟨u,hu⟩ := uniformizer_exists w
  let r : F := (algebraMap A F u)^j
  have hr : Valued.v r = exp (-(j:ℤ)) := by
    unfold r
    rw [map_pow,hu,← exp_nsmul]
    simp
  have h0 : Valued.v.restrict r ≠ 0 := by
    apply ne_of_gt
    rw [Valuation.restrict_pos_iff,hr]
    exact zero_lt_iff.mpr exp_ne_zero
  have hs : {y : F | Valued.v.restrict (y - algebraMap A F x) < Valued.v.restrict r}
      ∈ 𝓝 (algebraMap A F x) :=
    Valued.mem_nhds.mpr ⟨Units.mk0 _ h0,Subset.rfl⟩
  obtain ⟨y,hy⟩ := (w.denseRange_algebraMap E).mem_nhds hs
  refine ⟨y,?_⟩
  rw [← hr,← Valuation.restrict_lt_iff]
  exact hy

end
end Erdos366.Tile
