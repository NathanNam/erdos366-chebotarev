import T68LocalField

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

/-- Every integral local residue class has a global integral lift. -/
theorem local_approx (u : A) (hu : Valued.v (algebraMap A F u) = exp (-1 : ℤ))
    (j : ℕ) (x : A) :
    ∃ a : 𝓞 E, algebraMap (𝓞 E) A a - x ∈ Ideal.span ({u^j} : Set A) := by
  obtain ⟨y,hy⟩ := local_approx_field w x j
  have hx : Valued.v (algebraMap A F x) ≤ 1 :=
    (adicCompletionIntegers.integers E w).map_le_one x
  have hb : exp (-(j:ℤ)) ≤ 1 := by
    rw [← exp_zero,exp_le_exp]
    exact neg_nonpos.mpr (Int.natCast_nonneg j)
  have hy' : w.valuation E y ≤ 1 := by
    rw [← valuedAdicCompletion_eq_valuation']
    have h := (Valued.v.map_add ((y:F) - algebraMap A F x) (algebraMap A F x)).trans
      (max_le (hy.le.trans hb) hx)
    rwa [sub_add_cancel] at h
  obtain ⟨a,ha⟩ := w.exists_valuation_sub_lt_of_integer hy' (Units.mk0 _ (exp_ne_zero (a := -(j:ℤ))))
  refine ⟨a,?_⟩
  rw [local_pow w u hu,map_sub,map_local_eq]
  have ha' : Valued.v (((algebraMap (𝓞 E) E a : E) : F) - (y : F)) < exp (-(j:ℤ)) := by
    have hs : ((algebraMap (𝓞 E) E a - y : E) : F) =
        (((algebraMap (𝓞 E) E a : E) : F) - (y : F)) :=
      map_sub (algebraMap E F) _ _
    rw [← hs,valuedAdicCompletion_eq_valuation']
    exact ha
  have h := (Valued.v.map_add (((algebraMap (𝓞 E) E a : E) : F) - (y : F))
    ((y:F) - algebraMap A F x)).trans (max_le ha'.le hy.le)
  rwa [sub_add_sub_cancel] at h

end
end Erdos366.Tile
