import SK1558End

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


open Erdos366.UniformStep (grain pad grain_le pad_budget log_large)
open Real
omit [IsGalois ℚ E]
theorem small1762 (E : Type) [Field E] [NumberField E] (C : ℝ) (k : ℕ) :
    ∀ᶠ G : ℕ in atTop, eta1547 E C G ≤ tiny (k+1) G ∧
      3*Erdos366.MomentProof.bump (log G) ≤ tiny (k+1) G := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), log_large (((k+1:ℕ):ℝ) + 3),
    Erdos366.MomentProof.bump_negligible ((k+1:ℕ):ℝ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (C * Fintype.card Gal(E/ℚ)))] with G hG hl he hsize
  have hg : 0 < (G:ℝ) := Nat.cast_pos.mpr hG
  have hlog : 1 ≤ log G := le_trans (by have := Nat.cast_nonneg (α := ℝ) (k+1); linarith) hl
  rw [Real.rpow_neg hg.le,Real.rpow_natCast,← one_div] at he
  refine ⟨?_,he⟩
  have B := pad_budget (P:= ((k+1:ℕ):ℝ)-301) hg hlog (by linarith only [hl])
  rw [zero_add,sub_add_cancel,Real.rpow_natCast] at B
  refine le_trans ?_ B
  unfold eta1547 toll1547
  have hn := mul_le_mul_of_nonneg_right hsize
    (show 0 ≤ (G:ℝ) * grain G from mul_nonneg hg.le (Real.exp_pos _).le)
  have le := mul_le_mul_of_nonneg_left (grain_le hlog) (sq_nonneg (G:ℝ))
  have pos := mul_nonneg (sq_nonneg (G:ℝ)) (Erdos366.UniformStep.pad_pos G).le
  linarith only [hn,le,pos]

theorem absorb1762 {k : ℕ} {A K W M D b : ℝ} (hg : 3 ≤ (G:ℝ))
    (hA : A + ((k+1:ℕ):ℝ) * log G ≤ W + D)
    (hK : K ≤ M + tiny (k+1) G) (hM : 0 ≤ M)
    (hb : b ≤ tiny (k+1) G) :
    (exp K * exp (W+D+b) + exp A)^2 ≤
      exp (2 * (W + M + D + tiny k G)) := by
  have hp : 0 < (G:ℝ) := lt_of_lt_of_le (by norm_num) hg
  let ε := tiny (k+1) G
  have he : 0 ≤ ε := by unfold ε tiny; positivity
  let U := W + M + D + 2*ε
  have main : exp K * exp (W+D+b) ≤ exp U := by
    rw [←exp_add]
    apply exp_le_exp.mpr
    unfold U ε
    linarith only [hK,hb]
  have noise : exp A ≤ exp U * ε := by
    have ht : A ≤ U - ((k+1:ℕ):ℝ) * log G := by unfold U; linarith only [hA,hM,he]
    refine (exp_le_exp.mpr ht).trans_eq ?_
    rw [exp_sub,exp_nat_mul,exp_log hp]
    unfold ε tiny
    rw [mul_one_div]
  have target : U + ε ≤ W + M + D + tiny k G := by
    have heq : tiny k G = (G:ℝ) * ε := by unfold ε tiny; rw [pow_succ]; field_simp
    unfold U
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_right hg he]
  have h : exp K * exp (W+D+b) + exp A ≤ exp (W + M + D + tiny k G) := by
    refine (add_le_add main noise).trans (le_trans ?_ (exp_le_exp.mpr target))
    rw [exp_add U ε]
    have hl := mul_le_mul_of_nonneg_left (add_one_le_exp ε) (exp_pos U).le
    linarith only [hl]
  rw [two_mul,exp_add (W + M + D + tiny k G) (W + M + D + tiny k G),←sq]
  exact pow_le_pow_left₀ (by positivity) h _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.small1762
#print axioms Erdos366.Skeleton.Neutral.absorb1762
