import SK183MinDefect

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open Real NumberField Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (Basis finrank)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Beal.NeutralSubstitution
open scoped Pointwise

/-- Projective height on lines, extended by zero on non-lines. -/
def lineHeight183 (L : Submodule K (Row K)) : ℝ :=
  if h : ∃ x : Row K, x ≠ 0 ∧ L = K ∙ x then rowHeight h.choose else 0

theorem lineHeightEq183 {L : Submodule K (Row K)} {x : Row K} (hx : x ≠ 0)
    (hl : L = K ∙ x) : lineHeight183 L = rowHeight x := by
  have h : ∃ y : Row K, y ≠ 0 ∧ L = K ∙ y := ⟨x,hx,hl⟩
  rw [lineHeight183, dite_eq_left h]
  have hy : h.choose ∈ K ∙ x := by
    rw [hl.symm.trans h.choose_spec.2]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hy
  have hn : a ≠ 0 := by
    rintro rfl
    exact h.choose_spec.1 (ha.symm.trans (zero_smul _ _))
  rw [← ha]
  exact good_sup.height_smul hn x

theorem rowInf183 {F : FinPlace K → Box K} {T : ℝ} {x : Row K}
    (hx : x ≠ 0) (h : x ∈ rowBall183 F T) (v : InfinitePlace K) :
    log (Gauge.sup (.inf v : Place K) x) ≤ T :=
  (log_le_iff_le_exp (good_sup.pos _ hx)).mpr (ciSup_le (h.2 v))

variable {I : Type} [Fintype I] (f : I → Row K →ₗ[K] K)

/-- Two finite-place budgets for a nonzero admissible row. First use
the full allowance; then replace it locally by any nonzero coefficient
from the fixed list, including the last nonzero coefficient. -/
def lineBudget183 (x : Row K) (U V : ℝ) : Prop :=
  (∃ (a : Place K → ℝ) (m : ℝ), HasMean a m ∧ m ≤ U ∧ (∀ v, 0 ≤ a (.inf v)) ∧
    ∀ v : FinPlace K, log (Gauge.sup v.place x) ≤ a (.fin v)) ∧
  (∃ (a : Place K → ℝ) (m : ℝ), HasMean a m ∧ m ≤ V ∧ (∀ v, 0 ≤ a (.inf v)) ∧
    ∀ v : FinPlace K, log (Gauge.sup v.place x) ≤ a (.fin v) ∨
      ∃ i, f i x ≠ 0 ∧ log (v.abv (f i x)) ≤ a (.fin v))

/-- The line-height input used by the bounded-run argument. The second
budget allows an error s ε/8 over the nominal stable bound s Δ when
T = s (-Δ - ε/2). The constant C is fixed before choosing the band. -/
theorem lineBounds183 :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : FinPlace K → Box K) (R T s ε L : ℝ), 1 ≤ s → 0 < ε → bad183 F R T →
      (∀ x ∈ rowBall183 F T, x ≠ 0 →
        lineBudget183 f x (L * s - T) (-T - s * (3*ε/8))) →
      let H := Fintype.card I * (lineHeight183 (line183 F R) + C)
      H ≤ (Fintype.card I * (L + C)) * s ∧ s * (ε/4) < H := by
  obtain ⟨C,hC,hd⟩ := switch183 f
  refine ⟨C,hC,?_⟩
  intro F R T s ε L hs hε hbad hall H
  obtain ⟨x,hx,ht,he⟩ := hbad
  obtain ⟨⟨a,m,ha,hm,hA,hb⟩,⟨a',m',ha',hm',hA',hb'⟩⟩ := hall x ht hx
  have hu : rowHeight x ≤ m + T := by
    apply (good_sup.hasMean_height x).le (ha.add (hasMean_arch _))
    rintro (v|v)
    · rw [arch_eq (by simp)]
      exact (rowInf183 hx ht v).trans (le_add_of_nonneg_left (hA v))
    · rw [arch_eq_zero (by simp),add_zero]
      exact hb v
  have hl := hd x (ha'.add (hasMean_arch T)) (by
    rintro (v|v)
    · rw [arch_eq (by simp)]
      exact Or.inl ((rowInf183 hx ht v).trans (le_add_of_nonneg_left (hA' v)))
    · rw [arch_eq_zero (by simp),add_zero]
      exact hb' v)
  change Fintype.card I * (lineHeight183 (line183 F R) + C) ≤ _ ∧
    _ < Fintype.card I * (lineHeight183 (line183 F R) + C)
  rw [lineHeightEq183 hx he]
  constructor
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [hm,hu,mul_le_mul_of_nonneg_left hs hC]
  · have hpos : 0 < s * ε := mul_pos (zero_lt_one.trans_le hs) hε
    linarith only [hm',hl,rowHeight_nonneg x,hpos]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lineHeight183
#print axioms Erdos366.Skeleton.Neutral.lineHeightEq183
#print axioms Erdos366.Skeleton.Neutral.rowInf183
#print axioms Erdos366.Skeleton.Neutral.lineBudget183
#print axioms Erdos366.Skeleton.Neutral.lineBounds183
