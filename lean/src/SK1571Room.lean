import SK1557Data
import SK1544End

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


open Global366.GainLink.Packet
open scoped BigOperators NumberField
open Real Module
set_option maxHeartbeats 5200000
set_option maxRecDepth 18500

omit [IsGalois ℚ E]

theorem room1571 (pr : Finset Nat.Primes) (A C : ℝ) (n : ℕ) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hg : 1 ≤ (G:ℝ))
    (hK : 2*(A + log (modulus pr 1) + C + 3*(n:ℝ)) ≤ (G:ℝ))
    (p l : ℕ) (hp : log p ≤ (G:ℝ)^6 + 1 + Erdos366.UniformStep.grain G) (hl : l ≤ G^40)
    (D : ℝ) (hD : (G:ℝ)^100 / 2 - A * (G:ℝ)^5 ≤ D) :
    0 ≤ D - log (modulus pr l) ∧ C * (p:ℝ)^n ≤ exp (D - log (modulus pr l)) := by
  have grain : Erdos366.UniformStep.grain G ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (log_natCast_nonneg G) _))
  have pm : log p ≤ 3*(G:ℝ)^40 := by
    have low : 1 ≤ (G:ℝ)^6 := one_le_pow₀ hg
    have high : (G:ℝ)^6 ≤ (G:ℝ)^40 := pow_le_pow_right₀ hg (by decide)
    linarith only [hp,grain,low,high]
  have ml : log (modulus pr l) ≤ log (modulus pr 1) * (G:ℝ)^40 := by
    have hm : modulus pr l = (modulus pr 1)^l := by simp only [modulus,pow_one]
    rw [hm,Nat.cast_pow,log_pow,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (log_natCast_nonneg _)
  have large : (A + log (modulus pr 1) + C + 3*(n:ℝ)) * (G:ℝ)^40 ≤ (G:ℝ)^100 / 2 := by
    have lb := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ (G:ℝ)^40)
    have ub : (G:ℝ) * (G:ℝ)^40 ≤ (G:ℝ)^100 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hg (by decide)
    linarith only [lb,ub]
  have need : C + (n:ℝ) * log p ≤ D - log (modulus pr l) := by
    have b₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg (show 5 ≤ 40 by decide)) ha
    have b₂ := le_mul_of_one_le_right hc (one_le_pow₀ (n:=40) hg)
    have b₃ := mul_le_mul_of_nonneg_left pm (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [large,ml,b₁,b₂,b₃,hD]
  refine ⟨(add_nonneg hc (mul_nonneg (Nat.cast_nonneg n) (log_natCast_nonneg p))).trans need,?_⟩
  refine le_trans ?_ (exp_le_exp.mpr need)
  rw [exp_add,exp_nat_mul]
  have pe : (p:ℝ) ≤ exp (log p) := by
    rcases p.eq_zero_or_pos with h|h
    · exact (by rw [h,Nat.cast_zero]; positivity)
    · exact (exp_log (by positivity : 0 < (p:ℝ))).symm.le
  exact mul_le_mul (by linarith only [add_one_le_exp C])
    (pow_le_pow_left₀ (Nat.cast_nonneg p) pe n) (by positivity) (exp_pos _).le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.room1571
