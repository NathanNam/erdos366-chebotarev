import SK203Clip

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


open scoped BigOperators
open Finset
variable {I : Type} [Fintype I] [Nonempty I]

/-- Only the lower tail and the sweep from the low constant depth are
needed for an upper bound on the discrepancy. -/
theorem top263 (f : (I → ℝ) → ℝ) (w : I → ℝ) (c : ℝ)
    (d : I → ℝ) {W R B T e : ℝ} (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hw : ∀ i, w i ≤ W) (hf : Monotone f) :
    let μ := 𝔼 i, d i
    let lo : I → ℝ := fun _ => μ-B
    let L := d ⊔ lo
    let F := linear203 w c
    (𝔼 i, max (μ-B-d i) 0) ≤ T →
    f lo - F lo ≤ e →
    f L - f lo ≤ F L - F lo + R * (𝔼 i, (L i - lo i)) + e →
    f d - F d ≤ 2*e + R*B + (W+R)*T := by
  intro μ lo L F hu hlo hL
  have hdL : d ≤ L := le_sup_left
  have hu' : (𝔼 i, (L i - d i)) ≤ T := by
    refine le_trans (expect_le_expect fun i _ => ?_) hu
    change max (d i) (μ-B) - d i ≤ _
    rcases le_total (d i) (μ-B) with h|h <;> simp [h]
  have hfL : F L - F d ≤ W*T := linearCost203 _ _ _ _ hw hW hdL hu'
  have h₁ : (𝔼 i, (L i - lo i)) ≤ B+T := by
    unfold lo
    rw [expect_sub_distrib,Fintype.expect_const]
    rw [expect_sub_distrib] at hu'
    unfold μ
    linarith only [hu']
  linarith only [hf hdL,hL,hlo,hfL,mul_le_mul_of_nonneg_left h₁ hR]

/-- Only the upper tail and the sweep to the high constant depth are
needed for a lower bound on the discrepancy. -/
theorem bottom263 (f : (I → ℝ) → ℝ) (w : I → ℝ) (c : ℝ)
    (d : I → ℝ) {W R B T e : ℝ} (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hw : ∀ i, w i ≤ W) (hf : Monotone f) :
    let μ := 𝔼 i, d i
    let hi : I → ℝ := fun _ => μ+B
    let H := d ⊓ hi
    let F := linear203 w c
    (𝔼 i, max (d i - (μ+B)) 0) ≤ T →
    F hi - f hi ≤ e →
    f hi - f H ≤ F hi - F H + R * (𝔼 i, (hi i - H i)) + e →
    F d - f d ≤ 2*e + R*B + (W+R)*T := by
  intro μ hi H F ht hhi hH
  have hHd : H ≤ d := inf_le_left
  have ht' : (𝔼 i, (d i - H i)) ≤ T := by
    refine le_trans (expect_le_expect fun i _ => ?_) ht
    change d i - min (d i) (μ+B) ≤ _
    rcases le_total (d i) (μ+B) with h|h <;> simp [h]
  have hfH : F d - F H ≤ W*T := linearCost203 _ _ _ _ hw hW hHd ht'
  have h₂ : (𝔼 i, (hi i - H i)) ≤ B+T := by
    unfold hi
    rw [expect_sub_distrib,Fintype.expect_const]
    rw [expect_sub_distrib] at ht'
    unfold μ
    linarith only [ht']
  linarith only [hf hHd,hH,hhi,hfH,mul_le_mul_of_nonneg_left h₂ hR]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.top263
#print axioms Erdos366.Skeleton.Neutral.bottom263
