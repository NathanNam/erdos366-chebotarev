import SK249Table

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Skeleton.ShortRows

omit [IsGalois ℚ E] in
/-- A witness for an outer band is still a witness on a nested band.
Each active cell stays active. The change of the left endpoint costs
at most the relative outer width times the absolute target. -/
theorem nested277 (D : Mesh) (q : Gal(E/ℚ) → ℕ → ℕ) {δ ε η θ : ℝ}
    (hd : 0 < δ) (he : 0 < ε)
    (harch : θ + (Real.exp δ - 1) * |target249 D q| ≤ η) (ht : 0 ≤ θ)
    {j k : ℕ} (hj : element249 D q θ (Real.exp δ) j)
    (hl : δ*j ≤ ε*k) (hu : ε*((k:ℝ)+1) ≤ δ*((j:ℝ)+1)) :
    element249 D q η (Real.exp ε) k := by
  have hjp := pow_pos (Real.exp_pos δ) j
  have hkp := pow_pos (Real.exp_pos ε) k
  have hδ := Real.one_lt_exp_iff.mpr hd
  have hε := Real.one_lt_exp_iff.mpr he
  have lhs : Real.exp δ ^ j ≤ Real.exp ε ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, mul_comm _ δ, mul_comm _ ε]
    exact hl
  have rhs : Real.exp ε * Real.exp ε ^ k ≤ Real.exp δ * Real.exp δ ^ j := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    linarith only [hu]
  obtain ⟨z,hz,hf,ha⟩ := hj
  refine ⟨z,hz,?_,?_⟩
  · intro v
    refine (hf v).trans (pow_le_pow_right₀ (by exact_mod_cast v.resPrime.property.one_lt.le) ?_)
    unfold quota249
    by_cases h : ∃ m, resonant D (Real.exp δ ^ j) (Real.exp δ) v.resPrime m
    · obtain ⟨m,hm⟩ := h
      have hp := Nat.cast_nonneg (α := ℝ) v.resPrime.val
      have hm' : resonant D (Real.exp ε ^ k) (Real.exp ε) v.resPrime m :=
        ⟨hm.1,hm.2.1.trans (div_le_div_of_nonneg_right lhs hp),
          (div_le_div_of_nonneg_right rhs hp).trans hm.2.2⟩
      rw [constOn200 D _ hjp hδ hm,constOn200 D _ hkp hε hm']
    · rw [constOff200 D _ h]
      exact Nat.zero_le _
  · intro τ
    refine (ha τ).trans (Real.exp_le_exp.mpr ?_)
    have hstep : Real.exp ε ^ k - Real.exp δ ^ j ≤ (Real.exp δ - 1) * Real.exp ε ^ k := by
      linarith only [rhs,le_mul_of_one_le_left hkp.le hε.le,
        mul_le_mul_of_nonneg_left lhs (sub_nonneg.mpr hδ.le)]
    linarith only [mul_le_mul_of_nonneg_right lhs ht, mul_le_mul_of_nonneg_left harch hkp.le,
      mul_le_mul_of_nonneg_left (le_abs_self (target249 D q)) (sub_nonneg.mpr lhs),
      mul_le_mul_of_nonneg_right hstep (abs_nonneg (target249 D q))]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.nested277
