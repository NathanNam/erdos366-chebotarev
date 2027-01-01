import SK354Read
import SK348End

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station Finset
set_option maxHeartbeats 2700000
variable {M k r j Z : ℕ} {I J : Type} {X u v : ℝ} (T : Slots E M) (g : Aut E)

variable (U : S → S → Prop) (w : S → S → ℕ) (τ : E →ₐ[ℚ] ℂ) {B : ℕ}

omit [IsGalois ℚ E] in
theorem line358 (hw : ∀ b i, w b i ≤ B) (v : Coord n S → E) (b : S) :
    ‖τ (mix354 U w v (.inr b))‖^2 ≤
      (Fintype.card S : ℝ) * (B:ℝ)^2 * ∑ i : S, ‖τ (v (.inr i))‖^2 := by
  simp only [mix354,Sum.elim_inr,map_sum]
  rw [show (Fintype.card S : ℝ) * (B:ℝ)^2 = ∑ _ : S, (B:ℝ)^2 by
    rw [sum_const,card_univ,nsmul_eq_mul]]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => sq_nonneg _
  · exact fun _ _ => sq_nonneg _
  intro i _
  by_cases h : U b i
  · simp only [ite_eq_left h,map_mul,map_natCast,norm_mul,Complex.norm_natCast,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hw b i)) 2) (sq_nonneg _)
  · rw [ite_eq_right h,mul_zero,map_zero,norm_zero,show (0:ℝ)^2 = 0 by norm_num]
    positivity

omit [IsGalois ℚ E] in
theorem row358 (hw : ∀ b i, w b i ≤ B) (v : Coord n S → E) :
    (∑ i, ‖euclideanRow (mix354 U w v) τ i‖^2 / coordWeight i) ≤
      (1 + (Fintype.card S:ℝ) * (B:ℝ))^2 * ∑ i, ‖euclideanRow v τ i‖^2 / coordWeight i := by
  let C := (Fintype.card S:ℝ) * (B:ℝ)
  let A := ∑ i : Fin (n+1), ‖euclideanRow v τ (.inl i)‖^2 / coordWeight (n:=n) (S:=S) (.inl i)
  let D := ∑ i : S, ‖τ (v (.inr i))‖^2
  have ha : 0 ≤ A := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (coordWeight_pos _).le
  have hd : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 ≤ C := by unfold C; positivity
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,mul_add]
  simp only [coordWeight, Sum.elim_inr, div_one]
  change A + (∑ b : S, ‖τ (mix354 U w v (.inr b))‖^2) ≤ (1+C)^2 * A + (1+C)^2 * D
  refine add_le_add (le_mul_of_one_le_left ha (by nlinarith)) ?_
  refine (sum_le_sum fun b _ => line358 U w τ hw v b).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hd
  rw [show (Fintype.card S:ℝ) * (Fintype.card S * (B:ℝ)^2) = C^2 by unfold C; ring]
  exact pow_le_pow_left₀ hc (by linarith) 2

omit [IsGalois ℚ E] in
theorem hs358 (D Q : Inputs x y P S L n) (hw : ∀ b i, w b i ≤ B)
    (he : Q.flag.old = mix354 U w ∘ D.flag.old) :
    Q.HS2 τ ≤ (1+(Fintype.card S:ℝ)*(B:ℝ))^2 * D.HS2 τ := by
  unfold Inputs.HS2
  rw [he,mul_sum]
  exact sum_le_sum fun j _ => row358 U w τ hw (D.flag.old j)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.line358
#print axioms Erdos366.Skeleton.Neutral.row358
#print axioms Erdos366.Skeleton.Neutral.hs358
