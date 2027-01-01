import SK186FillBounds

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.Skeleton.Depths Erdos366.BatchGate Erdos366.RingGate
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8400

variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

variable (R : Matrix (Fin N) (Fin N) (𝓞 E))
  (u : Matrix (Fin N) Unit (𝓞 E))

theorem fillBoundedMat186 {Z W : ℝ} (hR : boundedEntries R Z) (hu : boundedEntries u Z)
    (w : FillIndex186 N → 𝓞 E) (hw : ∀ j σ, ‖fillEval186 σ (w j)‖ ≤ W) (hZW : Z ≤ W) :
    boundedEntries (fillMat186 R u w) W := by
  intro i j σ
  cases i with
  | inl i =>
    rw [fillTop186]
    cases j with
    | inl j => exact (hR i j σ).trans hZW
    | inr j => exact (hu i j σ).trans hZW
  | inr i =>
    cases i
    rw [fillEnd186]
    exact hw j σ

theorem fillBaseSmall186 (j : FillIndex186 N) (σ : E →ₐ[ℚ] ℂ) :
    ‖fillEval186 σ (fillBase186 R u (.inr ()) j)‖ ≤ 1 := by
  cases j with
  | inl j => change ‖fillEval186 σ 0‖ ≤ 1; simp
  | inr j => cases j; change ‖fillEval186 σ ((1 : Matrix Unit Unit (𝓞 E)) () ())‖ ≤ 1; simp

theorem fillFix186 (w y : FillIndex186 N → 𝓞 E)
    (hw : fillLinear186 R u w = 1)
    (hD : ∀ σ, 1 ≤ ‖fillEval186 σ R.det‖)
    {Z : ℝ} (hZ : 2 ≤ Z) {k l : ℕ}
    (hb : ∀ j σ, ‖fillEval186 σ ((w - R.det • y) j)‖ ≤ Z^k)
    (hdet : ∀ σ, ‖fillEval186 σ (fillLinear186 R u (w - R.det • y))‖ ≤ Z^l) :
    ∃ x : FillIndex186 N → 𝓞 E,
      fillLinear186 R u x = 1 ∧ ∀ j σ, ‖fillEval186 σ (x j)‖ ≤ Z^(k+(0+l+1)+1) := by
  let b := w - R.det • y
  let a := fillLinear186 R u y
  have he : fillLinear186 R u b + R.det * a = 1 := by
    rw [show b = w - R.det • y from rfl,map_sub,map_smul,smul_eq_mul]
    exact (sub_add_cancel _ _).trans hw
  refine ⟨b + a • fillBase186 R u (.inr ()), ?_,fun j σ => ?_⟩
  · rw [map_add,map_smul,smul_eq_mul,fillBaseDet186,mul_comm a]
    exact he
  · have ha : ‖fillEval186 σ a‖ ≤ Z^(0+l+1) := by
      refine (fillCorrect186 σ R.det a _ (hD σ) he).trans ?_
      refine le_trans (add_le_add le_rfl (hdet σ)) ?_
      simpa only [pow_zero] using fillPlus186 hZ 0 l
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
    refine (norm_add_le _ _).trans (le_trans ?_ (fillPlus186 hZ k (0+l+1)))
    rw [norm_mul]
    exact add_le_add (hb j σ) ((mul_le_of_le_one_right (norm_nonneg _)
      (fillBaseSmall186 R u j σ)).trans ha)

/-- Reduction of any raw determinant-one row modulo D, with a
single scalar correction in the final position. The exponent is
uniform for all prime choices and all entry bounds Z ≥ 2. -/
theorem fillReduce186 (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ k : ℕ, ∀ (Z : ℝ), 2 ≤ Z →
      ∀ (R : Matrix (Fin n) (Fin n) (𝓞 K)) (u : Matrix (Fin n) Unit (𝓞 K)),
      boundedEntries R Z → boundedEntries u Z →
      (∀ σ, 1 ≤ ‖fillEval186 σ R.det‖ ∧ ‖fillEval186 σ R.det‖ ≤ Z^n) →
      (∃ w, fillLinear186 R u w = 1) →
      ∃ x, fillLinear186 R u x = 1 ∧ ∀ j σ, ‖fillEval186 σ (x j)‖ ≤ Z^k := by
  obtain ⟨r,hr⟩ := fillRound186 K
  let s := Fintype.card (FillIndex186 n)
  obtain ⟨t,ht⟩ := fillPower186 (Nat.factorial s)
  let b := n+r+1
  let d := t+b*s
  refine ⟨b+(0+d+1)+1,fun Z hZ R u hR hu hD hw => ?_⟩
  obtain ⟨w,hw⟩ := hw
  have ho := one_le_two.trans hZ
  have hz := zero_le_one.trans ho
  choose y hy using fun j => hr Z hZ R.det (w j) (fun σ => (hD σ).1)
  have hb : ∀ j σ, ‖fillEval186 σ ((w - R.det • y) j)‖ ≤ Z^b := by
    intro j σ
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    calc
      _ ≤ ‖fillEval186 σ R.det‖ * Z^r := hy j σ
      _ ≤ Z^n * Z^r := mul_le_mul_of_nonneg_right (hD σ).2 (pow_nonneg hz _)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ ho (by unfold b; omega)
  refine fillFix186 R u w y hw (fun σ => (hD σ).1) hZ hb (l := d) (fun σ => ?_)
  have hZb : Z ≤ Z^b := by
    simpa only [pow_one] using pow_le_pow_right₀ ho (show 1 ≤ b by unfold b; omega)
  refine (fillNormDet186 _ (fillBoundedMat186 R u hR hu _ hb hZb) σ).trans ?_
  change (Nat.factorial s : ℝ) * (Z^b)^s ≤ Z^(t+b*s)
  rw [pow_add Z t (b*s),pow_mul Z b s]
  exact mul_le_mul_of_nonneg_right (ht Z hZ) (pow_nonneg (pow_nonneg hz _) _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fillBoundedMat186
#print axioms Erdos366.Skeleton.Neutral.fillBaseSmall186
#print axioms Erdos366.Skeleton.Neutral.fillFix186
#print axioms Erdos366.Skeleton.Neutral.fillReduce186
