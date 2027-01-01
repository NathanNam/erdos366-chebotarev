import SK183MinLine
import SK183MinGlobal
import SK183MinTwo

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

theorem rowGauge183 (A : Set (FinPlace K)) (hA : A.Finite) :
    ∃ E : Place K → ℝ, ∀ F : FinPlace K → Box K,
      (∀ᶠ v in cofinite, F v = Box.std) →
      (∀ v, (F v).UnitDet v) →
      (∀ v ∉ A, (F v).Exact v) →
      ∀ {r : Place K → ℝ} {m}, HasMean r m →
        (∀ v, r (.fin v) ≤ (F v).vol) → (∀ v, r (.inf v) ≤ 0) →
        ∃ g : Place K → Row K → ℝ, Good g ∧ Rounds g E ∧ cost g ≤ -m ∧
          ∀ t, ball g t = rowBall183 F t := by
  obtain ⟨E,hE⟩ := globalBox183 (J := Fin 2) A hA
  refine ⟨E,?_⟩
  intro F hc hd he r m hm hf hi
  have heq (v : FinPlace K) :
      (Pi.basisFun K (Fin 2)).det (F v).b = (F v).det := by
    simp only [Pi.basisFun_repr, Basis.det_apply, Matrix.det_fin_two,
      Basis.toMatrix_apply, Box.det, mul_comm]
  refine hE (fun v => (F v).b) (fun v => (F v).w) ?_ ?_ he hm hf hi
  · exact hc.mono fun v hv => by rw [hv]; exact ⟨rfl,rfl⟩
  · exact fun v => by rw [heq]; exact hd v

/-- Rank two in Dminima/Dranktwo, with an explicit finite tolerance
for the mean log volume m. The fixed exceptional set A covers all
rounding. The other places need not be fixed as the scale varies. -/
theorem rankTwo183 (A : Set (FinPlace K)) (hA : A.Finite) :
    ∃ C : ℝ, ∀ F : FinPlace K → Box K,
      (∀ᶠ v in cofinite, F v = Box.std) →
      (∀ v, (F v).UnitDet v) →
      (∀ v ∉ A, (F v).Exact v) →
      ∀ {r : Place K → ℝ} {m}, HasMean r m →
        (∀ v, r (.fin v) ≤ (F v).vol) → (∀ v, r (.inf v) ≤ 0) →
      ∀ (s Δ ε : ℝ), 0 < s → 0 < ε → 2*C + 2*s*Δ - s*ε/2 ≤ m →
      (∃ B : Basis (Fin 2) K (Row K), ∀ i, B i ∈ rowBall183 F (s * (-Δ + ε))) ∨
      (∃ x : Row K, x ≠ 0 ∧ (∀ v, (F v).Contains v x) ∧
        (∀ (v : InfinitePlace K) i, v (x i) < exp (s * (-Δ - ε/2))) ∧
        ∀ y ∈ rowBall183 F (s * (-Δ + ε)), ∃ c : K, c • x = y) := by
  obtain ⟨E,hE⟩ := rowGauge183 A hA
  refine ⟨overhead183 2 E,?_⟩
  intro F hc hd he r m hm hf hi s Δ ε hs hε hcost
  obtain ⟨g,hg,hgE,hgC,heq⟩ := hE F hc hd he hm hf hi
  have hdim : finrank K (Row K) = 2 := by simp [Row]
  have hle : s * (-Δ - ε/2) ≤ s * (-Δ + ε) :=
    mul_le_mul_of_nonneg_left (by linarith) hs.le
  have hcst : cost g + 2 * overhead183 2 E ≤ s * (-Δ + ε) + s * (-Δ - ε/2) := by
    linarith only [hgC,hcost]
  rcases twoMinima183 hg hgE hdim hle hcst with ⟨B,hB⟩ | ⟨x,hx,hf',_,ht,hl⟩
  · exact Or.inl ⟨B,fun i => by rw [← heq]; exact hB i⟩
  · rw [heq] at hf' hl
    refine Or.inr ⟨x,hx,hf'.1,?_,hl⟩
    have hu : x ∈ ball g (radius183 g x) :=
      (ballIff183 hg hx).mpr ⟨latticeMem183 (show x ∈ ball g (s * (-Δ - ε/2)) by rw [heq]; exact hf'),le_rfl⟩
    rw [heq] at hu
    exact fun v i => (hu.2 v i).trans_lt (exp_lt_exp.mpr ht)

theorem shortOrLine183 (A : Set (FinPlace K)) (hA : A.Finite) :
    ∃ C : ℝ, ∀ F : FinPlace K → Box K,
      (∀ᶠ v in cofinite, F v = Box.std) →
      (∀ v, (F v).UnitDet v) →
      (∀ v ∉ A, (F v).Exact v) →
      ∀ {r : Place K → ℝ} {m}, HasMean r m →
        (∀ v, r (.fin v) ≤ (F v).vol) → (∀ v, r (.inf v) ≤ 0) →
      ∀ (s Δ ε : ℝ), 0 < s → 0 < ε → 2*C + 2*s*Δ - s*ε/2 ≤ m →
      (∃ B : Basis (Fin 2) K (Row K), ∀ i, B i ∈ rowBall183 F (s * (-Δ + ε))) ∨
      bad183 F (s * (-Δ + ε)) (s * (-Δ - ε/2)) := by
  obtain ⟨C,hC⟩ := rankTwo183 A hA
  refine ⟨C,?_⟩
  intro F hc hd he r m hm hf hi s Δ ε hs hε hcost
  refine (hC F hc hd he hm hf hi s Δ ε hs hε hcost).imp_right ?_
  rintro ⟨x,hx,hf',ht,hl⟩
  refine ⟨x,hx,⟨hf',fun v i => (ht v i).le⟩,lineGen183 ?_ hl⟩
  exact ⟨hf',fun v i => (ht v i).le.trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hs.le))⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rowGauge183
#print axioms Erdos366.Skeleton.Neutral.rankTwo183
#print axioms Erdos366.Skeleton.Neutral.shortOrLine183
