import SK183MinBall
import OAI.NumberTheory.Beal.NeutralSubstitution.Minkowski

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

/-- Finite and archimedean constraints given by the box predicate used in the library's
rank-two substitution argument. -/
def rowBall183 (F : FinPlace K → Box K) (R : ℝ) : Set (Row K) :=
  {x | (∀ v, (F v).Contains v x) ∧
       ∀ (v : InfinitePlace K) (i : Fin 2), v (x i) ≤ exp R}

open scoped Pointwise

/-- The span of all rows in a ball. On a deficient band it is a line. -/
def line183 (F : FinPlace K → Box K) (R : ℝ) : Submodule K (Row K) :=
  Submodule.span K (rowBall183 F R)

/-- The row at the exceptional radius generates the span of the entire
larger ball. In particular this line is independent of any choice of row. -/
def bad183 (F : FinPlace K → Box K) (R T : ℝ) : Prop :=
  ∃ x : Row K, x ≠ 0 ∧ x ∈ rowBall183 F T ∧ line183 F R = K ∙ x

variable {F G : FinPlace K → Box K} {R T U W : ℝ}

theorem lineGen183 {x : Row K} (hx : x ∈ rowBall183 F R)
    (hl : ∀ y ∈ rowBall183 F R, ∃ c : K, c • x = y) :
    line183 F R = K ∙ x := by
  exact le_antisymm (Submodule.span_le.mpr fun y hy =>
    Submodule.mem_span_singleton.mpr (hl y hy))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span hx)))

theorem persist183 (hf : bad183 F R T) (hg : bad183 G U W) {c : K} (hc : c ≠ 0)
    (hcarry : ∀ x ∈ rowBall183 F T, c • x ∈ rowBall183 G U) :
    line183 F R = line183 G U := by
  obtain ⟨x,hx,ht,he⟩ := hf
  obtain ⟨y,_,_,he'⟩ := hg
  have hm : c • x ∈ line183 G U := Submodule.subset_span (hcarry x ht)
  have h : x ∈ line183 G U := by
    simpa [hc] using Submodule.smul_mem _ c⁻¹ hm
  rw [he,he']
  rw [he'] at h
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
  have hn : a ≠ 0 := by rintro rfl; exact hx (ha.symm.trans (zero_smul _ _))
  apply le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h))
  apply Submodule.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  exact Submodule.mem_span_singleton.mpr ⟨a⁻¹,by rw [←ha, inv_smul_smul₀ hn]⟩

/-- It suffices to check the extra finite constraints and the entire
archimedean expansion of the scalar separately. -/
theorem carry183 {c : K}
    (hfin : ∀ x : Row K, (∀ v, (F v).Contains v x) → ∀ v, (G v).Contains v (c • x))
    (hinf : ∀ v : InfinitePlace K, v c ≤ exp (U - T)) :
    ∀ x ∈ rowBall183 F T, c • x ∈ rowBall183 G U := by
  intro x hx
  refine ⟨hfin _ hx.1, fun v i => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,map_mul]
  refine (mul_le_mul (hinf v) (hx.2 v i) ((Place.inf v).abv.nonneg (x i)) (exp_pos _).le).trans ?_
  rw [← exp_add, sub_add_cancel]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rowBall183
#print axioms Erdos366.Skeleton.Neutral.line183
#print axioms Erdos366.Skeleton.Neutral.bad183
#print axioms Erdos366.Skeleton.Neutral.lineGen183
#print axioms Erdos366.Skeleton.Neutral.persist183
#print axioms Erdos366.Skeleton.Neutral.carry183
