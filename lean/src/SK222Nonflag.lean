import SK221Unit
import SK199Away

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


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep
open Erdos366.Skeleton.ShortRows

omit [IsGalois ℚ E] in
theorem integralProduct222 (v : FinPlace E) {a b : E}
    (ha : v.abv a ≤ 1) (hb : v.abv b ≤ 1) : v.abv (a*b) ≤ 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right (v.abv.nonneg a) hb).trans ha

omit [IsGalois ℚ E] in
theorem integralMinus222 (v : FinPlace E) {a b : E}
    (ha : v.abv a ≤ 1) (hb : v.abv b ≤ 1) : v.abv (a-b) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (v.isNonarchimedean _ _).trans (max_le ha (by simpa using hb))

omit [IsGalois ℚ E] in
theorem insideStd222 (v : FinPlace E) (z : Row E) (hz : ∀ i, v.abv (z i) ≤ 1) :
    (Box.std : Box E).Contains v z := by
  refine ⟨z,fun i => by simpa [Box.std] using hz i,?_⟩
  simpa [Box.std] using ((Pi.basisFun E (Fin 2)).sum_repr z).symm

omit [IsGalois ℚ E] in
theorem sameBox222 (v : FinPlace E) (B : Box E) (c : E) (hc : v.abv c ≤ 1)
    (z : Row E) (hz : B.Contains v z) : B.Contains v (c • z) := by
  obtain ⟨a,ha,rfl⟩ := hz
  refine ⟨fun i => c * a i,fun i => ?_,?_⟩
  · rw [map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) hc).trans (ha i)
  · simp only [Finset.smul_sum, mul_smul]

omit [IsGalois ℚ E] in
/-- The inverse of this integral determinant-one frame is integral.
A new resonance therefore permits every integral row. -/
theorem enter222 (v : FinPlace E) (Q : Quad E) {a : ℝ} (ha : 0 ≤ a)
    (hd : Q.det = 1) (hQ : v.abv Q.a ≤ 1 ∧ v.abv Q.b ≤ 1 ∧
      v.abv Q.c ≤ 1 ∧ v.abv Q.d ≤ 1)
    (z : Row E) (hz : ∀ i, v.abv (z i) ≤ 1) :
    (quadBox221 Q a 0).Contains v z := by
  obtain ⟨ha',hb',hc',hd'⟩ := hQ
  refine ⟨![z 0 * Q.d - z 1 * Q.c, z 1 * Q.a - z 0 * Q.b],fun i => ?_,?_⟩
  · fin_cases i
    · exact (integralMinus222 v (integralProduct222 v (hz 0) hd')
        (integralProduct222 v (hz 1) hc')).trans (Real.one_le_exp_iff.mpr ha)
    · exact (integralMinus222 v (integralProduct222 v (hz 1) ha')
        (integralProduct222 v (hz 0) hb')).trans Real.exp_zero.symm.le
  · unfold Quad.det at hd
    funext i
    fin_cases i
    · simp [quadBox221, Fin.sum_univ_two]
      linear_combination -(z 0) * hd
    · simp [quadBox221, Fin.sum_univ_two]
      linear_combination -(z 1) * hd

omit [IsGalois ℚ E] in
/-- Paying the first coordinate's allowance restores integrality on
leaving a resonant cell. -/
theorem leave222 (v : FinPlace E) (Q : Quad E) (a : ℝ)
    (hQ : v.abv Q.a ≤ 1 ∧ v.abv Q.b ≤ 1 ∧
      v.abv Q.c ≤ 1 ∧ v.abv Q.d ≤ 1)
    (c : E) (hc : v.abv c ≤ 1) (hca : v.abv c ≤ (Real.exp a)⁻¹)
    (z : Row E) (hz : (quadBox221 Q a 0).Contains v z) :
    ∀ i, v.abv ((c • z) i) ≤ 1 := by
  obtain ⟨b,hb,rfl⟩ := hz
  have hb₀ : v.abv (c * b 0) ≤ 1 := by
    rw [map_mul]
    exact (mul_le_mul hca (show v.abv (b 0) ≤ Real.exp a from hb 0)
      (v.abv.nonneg _) (by positivity)).trans (inv_mul_cancel₀ (Real.exp_pos a).ne').le
  have hb₁ := integralProduct222 v hc
    ((show v.abv (b 1) ≤ Real.exp 0 from hb 1).trans Real.exp_zero.le)
  intro i
  have hl : v.abv ((quadBox221 Q a 0).b 0 i) ≤ 1 := by
    fin_cases i
    · exact hQ.1
    · exact hQ.2.1
  have hr : v.abv ((quadBox221 Q a 0).b 1 i) ≤ 1 := by
    fin_cases i
    · exact hQ.2.2.1
    · exact hQ.2.2.2
  rw [Fin.sum_univ_two,smul_add,← mul_smul,← mul_smul,Pi.add_apply]
  exact (v.isNonarchimedean _ _).trans
    (max_le (integralProduct222 v hb₀ hl) (integralProduct222 v hb₁ hr))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.integralProduct222
#print axioms Erdos366.Skeleton.Neutral.integralMinus222
#print axioms Erdos366.Skeleton.Neutral.insideStd222
#print axioms Erdos366.Skeleton.Neutral.sameBox222
#print axioms Erdos366.Skeleton.Neutral.enter222
#print axioms Erdos366.Skeleton.Neutral.leave222
