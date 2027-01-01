import SK954End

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


open MeasureTheory Real Profile Sensor Asymptotic
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) (I : Sector) {S C l : ℝ}
set_option maxHeartbeats 4400000
set_option maxRecDepth 25000

theorem integrated955 [Bose] {f : ℝ → ℝ} (hf : Integrable f logHaar) :
    toll L I f = Asymptotic.const L.U (I.mass * ∫ r, f r ∂logHaar) := by
  rw [toll,Asymptotic.mk_eq_const]
  exact (Bose.tends_μ L.lab I L.tendsto_b hf).comp L.tendsto_fst

theorem length955 (hc : 0 ≤ C) (hs : 2*C < S) :
    (log (S+C) - log (S-C))*C ≤ 4*C^2/S := by
  have hp : 0 < S := by linarith
  have hd : 0 < S-C := by linarith
  have hi : 0 < S+C := by positivity
  rw [← log_div hi.ne' hd.ne']
  have h := log_le_sub_one_of_pos (div_pos hi hd)
  refine (mul_le_mul_of_nonneg_right h hc).trans ?_
  have h₁ : (S+C)/(S-C)-1 = 2*C/(S-C) := by field_simp; ring
  rw [h₁]
  have h₂ := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*C)
    (half_pos hp) (by linarith : S/2 ≤ S-C)
  exact (mul_le_mul_of_nonneg_right h₂ hc).trans_eq (by ring)

theorem priced955 [Bose] (hl : 0 < l) (hc : 0 ≤ C) (hs : 2*C < S) :
    toll L I (strip953 S C l) ≤ Asymptotic.const L.U (I.mass * (4*C^2/S)) := by
  obtain ⟨hi,he⟩ := exact954 hl hc (by linarith : C < S)
  rw [integrated955 L I hi,he,const_le]
  exact mul_le_mul_of_nonneg_left (length955 hc hs) measureReal_nonneg

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.integrated955
#print axioms Erdos366.Skeleton.Neutral.length955
#print axioms Erdos366.Skeleton.Neutral.priced955
