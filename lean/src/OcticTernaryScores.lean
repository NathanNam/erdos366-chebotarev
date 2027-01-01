import OcticLocal

/- Extra gain at a marked prime three on the harmonic quartic. -/
namespace OcticScore
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def branchBonus (b : Bool) (m : ℕ) : ℝ :=
  if m=3 then (if b then 0.30330 else 0.31253)
  else if m=4 then (if b then 0.58812 else 0.42930)
  else (if b then 0.74682 else 0.52032) +
    ((m:ℝ)-5)*(if b then 0.07563 else 0.05747)

/-- Increase both test parameters by the same amount. -/
lemma score_shift {c d t σ : ℝ} (hd : 0 ≤ d) (hle : d ≤ c) (ht : 0 ≤ t) :
    score 3.87 σ c d + t*score 3.87 σ 1 1 ≤ score 3.87 σ (c+t) (d+t) := by
  have nn : 0 ≤ d*(2*c-d) := mul_nonneg hd (by linarith)
  have sc : √(d*(2*c-d)) ≤ c := by
    apply (sqrt_le_iff).mpr
    exact ⟨by linarith,by nlinarith [sq_nonneg (c-d)]⟩
  have tr : √(d*(2*c-d)) + t ≤ √((d+t)*(2*(c+t)-(d+t))) := by
    apply le_sqrt_of_sq_le
    nlinarith only [sq_sqrt nn,mul_le_mul_of_nonneg_right sc ht]
  have up := mul_le_mul_of_nonneg_left tr (show 0 ≤ exp (-σ/2)*√3.87 from by positivity)
  unfold score
  rw [show (1:ℝ)*(2*1-1)=1 by norm_num,sqrt_one,← mul_div_assoc,← add_div]
  exact (div_le_div_of_nonneg_right (by linarith only [up]) (by norm_num))

private lemma short_constants :
    0.453212 ≤ score 3.87 (hex.weightLog true) 1.15 0.5 ∧
    1.288002 ≤ score 3.87 (hex.weightLog true) 2.5 1.5 ∧
    1.996679 ≤ score 3.87 (hex.weightLog true) 3.5 2.5 ∧
    0.625607 ≤ score 3.87 (hex.weightLog true) 1 1 := by
  simp only [score,weightLog]
  exact ⟨by beal_num,by beal_num,by beal_num,by beal_num⟩

private lemma long_constants :
    0.564090 ≤ score 3.87 (hex.weightLog false) 2.309 1.5 ∧
    0.931381 ≤ score 3.87 (hex.weightLog false) 3.5 2.5 ∧
    1.272920 ≤ score 3.87 (hex.weightLog false) 4.5 3.5 ∧
    0.307996 ≤ score 3.87 (hex.weightLog false) 1 1 := by
  simp only [score,weightLog]
  exact ⟨by beal_num,by beal_num,by beal_num,by beal_num⟩

theorem ternary_test (b : Bool) (m : ℕ) (hm : 3 ≤ m) :
    ∃ c d : ℝ, c ≤ hex.depth 3 b m ∧ d ≤ hex.depth 3 b m - 1 ∧ 0 ≤ d ∧ d ≤ c ∧
      m*unitRate b - 1/2 + branchBonus b m ≤ 2*hex.vf 3 b + score 3.87 (hex.weightLog b) c d := by
  by_cases h3 : m=3
  · subst m
    cases b
    · refine ⟨2.309,1.5,?_,?_,?_,?_,?_⟩ <;>
        norm_num [branchBonus,unitRate,depth,vf,vd,wild,n]
      linarith only [long_constants.1]
    · refine ⟨1.15,0.5,?_,?_,?_,?_,?_⟩ <;>
        norm_num [branchBonus,unitRate,depth,vf,vd,wild,n]
      linarith only [short_constants.1]
  by_cases h4 : m=4
  · subst m
    cases b
    · refine ⟨3.5,2.5,?_,?_,?_,?_,?_⟩ <;>
        norm_num [branchBonus,unitRate,depth,vf,vd,wild,n]
      linarith only [long_constants.2.1]
    · refine ⟨2.5,1.5,?_,?_,?_,?_,?_⟩ <;>
        norm_num [branchBonus,unitRate,depth,vf,vd,wild,n]
      linarith only [short_constants.2.1]
  have ht : 0 ≤ (m:ℝ)-5 := sub_nonneg.mpr (by exact_mod_cast (show 5 ≤ m by omega))
  cases b
  · have t := score_shift (σ:=hex.weightLog false) (c:=4.5) (d:=3.5)
      (by norm_num) (by norm_num) ht
    have u := mul_le_mul_of_nonneg_left long_constants.2.2.2 ht
    refine ⟨4.5+((m:ℝ)-5),3.5+((m:ℝ)-5),?_,?_,?_,?_,?_⟩ <;>
      norm_num [branchBonus,h3,h4,unitRate,depth,vf,vd,wild,n] <;>
      linarith only [ht,t,u,long_constants.2.2.1]
  · have t := score_shift (σ:=hex.weightLog true) (c:=3.5) (d:=2.5)
      (by norm_num) (by norm_num) ht
    have u := mul_le_mul_of_nonneg_left short_constants.2.2.2 ht
    refine ⟨3.5+((m:ℝ)-5),2.5+((m:ℝ)-5),?_,?_,?_,?_,?_⟩ <;>
      norm_num [branchBonus,h3,h4,unitRate,depth,vf,vd,wild,n] <;>
      linarith only [ht,t,u,short_constants.2.2.1]

end
end OcticScore
#print axioms OcticScore.ternary_test

