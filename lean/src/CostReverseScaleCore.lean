import CostReverse
import Scale93

/-! Choose grid indices divisible by three to scale the witness to
    every integral contact depth. The slightly smaller form-1 weight
    is evaluated with a rational lower bound on the combined log. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Profile366 Fontaine93 Finset Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

private theorem ratio_gain {q f : ℝ} (hq : 0 < q) (hf : 0 < f)
    (hle : f/((3/4)^2*q^4*(5/4)^2) ≤ 1-0.000009) :
    log f + 0.000009 ≤ 2*log (3/4) + 4*log q + 2*log (5/4) := by
  have h := Real.log_le_sub_one_of_pos
    (show (0:ℝ)< f/((3/4)^2*q^4*(5/4)^2) by positivity)
  rw [log_div hf.ne' (by positivity),log_mul (by positivity) (by norm_num),
    log_mul (by norm_num) (by positivity),log_pow,log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at h
  linarith only [h,hle]

private theorem q_scale_form_one : (3:ℝ)/2 * (0.41021*3-0.150471) ≤
    Spectral93.Q 3 2 (1300317/mesh) (4/3) := by
  have h := ratio_gain (q:=140737488355328/126811822536675) (f:=4/3)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [mesh,Spectral93.Q,Spectral93.one,Spectral93.two,Spectral93.clip,max_def,min_def]
  linarith only [h]

def perDepth (f : Flag) : ℕ := if f.form=1 then 433439 else 290930

theorem reverse_three_scaled (f : Flag) (hf : f.form=1 ∨ f.form=3) :
    let w := 3*(perDepth f:ℝ)/mesh
    rate f*3 - (if f.form=1 then 0.150471 else 0.099806) ≤
      bands (G 3) (H 3 2) w - w * flagHeight f := by
  rcases hf with h|h
  · have hq := q_scale_form_one
    rw [← Spectral93.integrated_eq (by norm_num) (by norm_num) (by norm_num [mesh])] at hq
    change 3/2 * (0.41021*3 - 0.150471) ≤
      2/(4/3) * (bands (G 3) (H 3 2) (1300317/mesh) - (1300317/mesh)*log (4/3)/4) at hq
    norm_num [perDepth,h,rate,flagHeight,f.height] at hq ⊢
    linarith only [hq]
  · have hq := reverse_witness f (Or.inr h)
    norm_num [perDepth,h,reverseIndex] at hq ⊢
    exact hq

theorem reverse_scaled_bands (f : Flag) (hf : f.form=1 ∨ f.form=3) (m : ℝ) (hm : 0 ≤ m) :
    let w := m*(perDepth f:ℝ)/mesh
    rate f*m - (if f.form=1 then 0.150471 else 0.099806)*m/3 ≤
      bands (G m) (H m (m/3*2)) w - w*flagHeight f := by
  let a := (4/3:ℝ)*(f.form:ℝ)^2
  let w := 3*(perDepth f:ℝ)/mesh
  have hh := Spectral93.integrated_scaled (m/3) 3 2 w a (by positivity)
  have h1 : m/3*3 = m := by ring
  have h2 : m/3*w = m*(perDepth f:ℝ)/mesh := by unfold w; ring
  rw [h1,h2] at hh
  let z := m*(perDepth f:ℝ)/mesh
  change 2/(4/3) * (bands (G m) (H m (m/3*2)) z - z*log a/4) =
    m/3*(2/(4/3) * (bands (G 3) (H 3 2) w - w*log a/4)) at hh
  have hb := reverse_three_scaled f hf
  change rate f*3 - (if f.form=1 then 0.150471 else 0.099806) ≤
      bands (G 3) (H 3 2) w - w * flagHeight f at hb
  dsimp only
  rw [flagHeight,f.height] at hb ⊢
  dsimp only [z,a] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hb hm]

end
end Global366
#print axioms Global366.reverse_three_scaled
#print axioms Global366.reverse_scaled_bands
