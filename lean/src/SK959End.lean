import SK958End
import SK956End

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


open MeasureTheory Set Real Profile Sensor Asymptotic
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) (I : Sector) {N : ℕ} {S C : ℝ}
set_option maxHeartbeats 6500000
set_option maxRecDepth 32000

theorem mass959 (l : Fin (N+1) → ℝ) (hl : ∀ i, 0 < l i) (hc : 0 ≤ C) (hs : 2*C < S) :
    Integrable (fun r => 2 * stripSum958 S C l r) logHaar ∧
    (∫ r, 2 * stripSum958 S C l r ∂logHaar) ≤ (2:ℝ) * ((N+1:ℕ):ℝ) * (4*C^2/S) := by
  have h (j) := exact954 (hl j) hc (by linarith : C < S)
  have hi : Integrable (stripSum958 S C l) logHaar := integrable_finsetSum _
    (fun j _ => (h j).1)
  refine ⟨hi.const_mul 2,?_⟩
  unfold stripSum958
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => (h j).1)]
  simp only [fun j => (h j).2, Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (length955 hc hs) (by positivity)

theorem transfer959 [Bose] {f g q e : ℝ → ℝ}
    (hf : ∀ m, Integrable f ((L.lab m).μ I (L.b m)))
    (hg : ∀ m, Integrable g ((L.lab m).μ I (L.b m)))
    (hq : Integrable q logHaar) (he : Integrable e logHaar)
    (h : ∀ r, 0 < r → f r - g r + q r ≤ e r) :
    toll L I f - toll L I g + toll L I q ≤ toll L I e := by
  unfold toll
  rw [← mk_sub,← Asymptotic.mk_add]
  apply mk_mono
  refine Eventually.of_forall fun j => ?_
  have hm := (L.lab j.1).bose.μ_le_logHaar I (L.b j.1)
  dsimp only
  have hg' : Integrable (fun r => f r - g r) ((L.lab j.1).μ I (L.b j.1)) :=
    (hf j.1).sub (hg j.1)
  rw [← integral_sub (hf j.1) (hg j.1),
    ← integral_add hg' (hq.mono_measure hm)]
  exact integral_mono_ae (((hf j.1).sub (hg j.1)).add (hq.mono_measure hm))
    (he.mono_measure hm) ((μ_ae_pos (L.lab j.1) I (L.b j.1)).mono h)

theorem bound959 [Bose] (l δ : Fin (N+1) → ℝ) (hl : ∀ i, 0 < l i)
    (hc : 0 ≤ C) (hs : 2*C < S) {f g : ℝ → ℝ}
    (hf : ∀ m, Integrable f ((L.lab m).μ I (L.b m)))
    (hg : ∀ m, Integrable g ((L.lab m).μ I (L.b m)))
    (h : ∀ r, 0 < r → f r - g r + correction952 l δ r ≤ 2 * stripSum958 S C l r) :
    toll L I f - toll L I g ≤ Asymptotic.const L.U (I.mass *
      ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*C^2/S) - ∑ i, δ i/l i)) := by
  obtain ⟨hq,heq⟩ := signed956 L I l δ hl
  obtain ⟨he,he'⟩ := mass959 l hl hc hs
  have hv := transfer959 L I hf hg hq he h
  rw [heq,integrated955 L I he] at hv
  rw [mul_sub,map_sub,le_sub_iff_add_le]
  exact hv.trans (const_le.mpr (mul_le_mul_of_nonneg_left he' measureReal_nonneg))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mass959
#print axioms Erdos366.Skeleton.Neutral.transfer959
#print axioms Erdos366.Skeleton.Neutral.bound959
