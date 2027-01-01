import CostTangent
import BoxMaximum

/-! Two explicit mesh witnesses for the exact layer weights at
    slope depth three and differential depth at least two. Their
    logarithmic terms have nonnegative sum by rational comparison. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Profile366 Fontaine93 Finset Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Nat.Primes}

private theorem ratio_lo {q f : ℝ} (hq : 0 < q) (hf : 0 < f)
    (hle : f ≤ (3/4)^2*q^4*(5/4)^2) :
    log f ≤ 2*log (3/4) + 4*log q + 2*log (5/4) := by
  have h := log_le_log hf hle
  rw [log_mul (by positivity) (by norm_num),log_mul (by norm_num) (by positivity),
    log_pow,log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at h
  exact h

private theorem q_one : (3:ℝ)/2 * (0.41021*3-0.150471) ≤
    Spectral93.Q 3 2 (1300318/mesh) (4/3) := by
  have h := ratio_lo (q:=35184372088832/31703004396075) (f:=4/3)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [mesh,Spectral93.Q,Spectral93.one,Spectral93.two,Spectral93.clip,max_def,min_def]
  linarith only [h]

private theorem q_three : (3:ℝ)/2 * (0.19961*3-0.099806) ≤
    Spectral93.Q 3 2 (872790/mesh) 12 := by
  have h := ratio_lo (q:=4194304/2181975) (f:=12)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [mesh,Spectral93.Q,Spectral93.one,Spectral93.two,Spectral93.clip,max_def,min_def]
  linarith only [h]

def reverseIndex (f : Flag) : ℕ := if f.form=1 then 1300318 else 872790

theorem reverse_witness (f : Flag) (hf : f.form=1 ∨ f.form=3) :
    let w := (reverseIndex f:ℝ)/mesh
    rate f*3 - (if f.form=1 then 0.150471 else 0.099806) ≤
      bands (G 3) (H 3 2) w - w * flagHeight f := by
  let w := (reverseIndex f:ℝ)/mesh
  have hw : 0 < w := by unfold w reverseIndex; split_ifs <;> norm_num [mesh]
  let a := (4/3:ℝ)*(f.form:ℝ)^2
  have hq : 3/2 * (rate f*3 - (if f.form=1 then 0.150471 else 0.099806)) ≤
      Spectral93.Q 3 2 w a := by
    rcases hf with h|h
    · simpa [w,a,reverseIndex,rate,h] using q_one
    · norm_num [w,a,reverseIndex,rate,h]
      convert q_three using 1; norm_num
  rw [← Spectral93.integrated_eq (by norm_num) (by norm_num) hw a] at hq
  change 3/2 * (rate f*3 - (if f.form=1 then 0.150471 else 0.099806)) ≤
      2/(4/3) * (bands (G 3) (H 3 2) w - w*log a/4) at hq
  dsimp only
  rw [flagHeight,f.height]
  unfold a w at hq
  linarith only [hq]

end
end Global366
#print axioms Global366.reverse_witness
