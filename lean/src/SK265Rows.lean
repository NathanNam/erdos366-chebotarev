import SK264End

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


omit [IsGalois ℚ E] [NumberField E] in
/-- Each entry is a product of at most G factors. Counting all columns
by the word equivalence costs at most one further exponential factor. -/
theorem rows265 {I J : Type} [Fintype I] [Fintype J] {A : ℕ}
    (G : ℕ) (hg : 0 < G) (hi : Fintype.card I ≤ G)
    (word : Fin A ≃ (I → J)) (m : Matrix (Fin A) (Fin A) (𝓞 E))
    (F : I → Matrix J J (𝓞 E))
    (h : ∀ a b, m a b = ∏ i, F i (word a i) (word b i))
    (hf : ∀ i a b (φ : E →+* ℂ), ‖φ (F i a b)‖ ≤ Real.exp ((G:ℝ)^4))
    (a : Fin A) (φ : E →+* ℂ) :
    (∑ b, ‖φ (m a b)‖) ≤ Real.exp (((Fintype.card J:ℝ)+1)*(G:ℝ)^5) := by
  have hi' : (Fintype.card I : ℝ) ≤ G := Nat.cast_le.mpr hi
  have h₁ : (1:ℝ) ≤ G := by exact_mod_cast (show 1 ≤ G from hg)
  have h₅ : (G:ℝ) ≤ (G:ℝ)^5 := by
    simpa only [pow_one] using pow_le_pow_right₀ h₁ (show 1 ≤ (5:ℕ) by decide)
  have hp (b : Fin A) : ‖φ (m a b)‖ ≤ Real.exp ((G:ℝ)^5) := by
    let σ := φ.comp (algebraMap (𝓞 E) E)
    change ‖σ (m a b)‖ ≤ _
    rw [h,map_prod,norm_prod]
    calc
      _ ≤ ∏ _i : I, Real.exp ((G:ℝ)^4) := Finset.prod_le_prod₀
        (fun _ _ => norm_nonneg _) (fun i _ => hf i (word a i) (word b i) φ)
      _ ≤ _ := by
        rw [Finset.prod_const,Finset.card_univ,← Real.exp_nat_mul,Real.exp_le_exp]
        exact (mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ (G:ℝ)^4)).trans_eq (by ring)
  have hc : (Fintype.card (Fin A) : ℝ) ≤ Real.exp ((Fintype.card J:ℝ)*(G:ℝ)^5) := by
    rw [Fintype.card_congr word,Fintype.card_fun,Nat.cast_pow]
    have ht : (Fintype.card J:ℝ) ≤ Real.exp (Fintype.card J) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) ht _).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_comm]
    exact mul_le_mul_of_nonneg_left (hi'.trans h₅) (Nat.cast_nonneg _)
  refine (Finset.sum_le_card_nsmul Finset.univ _ _ (fun b _ => hp b)).trans ?_
  rw [Finset.card_univ,nsmul_eq_mul,add_mul,one_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rows265
