import LevelClip
import SupplyRate
import PaceClip

/-! Sum of the pair contributions on the actual floor mesh. -/
namespace Global366.LevelClip
open Finset SlotEnergy.Component SlotEnergy.Component.Interlace
open SlotEnergy.Component.Splice.Cross.Tail.Sink
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {n J i : ℕ} {a b : ℝ}

def step (n J i : ℕ) : ℝ := (Interlace.mesh n J (i+1):ℝ) - Interlace.mesh n J i

theorem step_bound (n : ℕ) (hj : 0 < J) (i : ℕ) :
    0 ≤ step n J i ∧ step n J i ≤ 1 + (n:ℝ)/(2*J) := by
  constructor
  · exact sub_nonneg.mpr (Nat.cast_le.mpr (mesh_mono n J (Nat.le_succ i)))
  have low : (n:ℝ)*i ≤ Interlace.mesh n J i * (2*(J:ℝ)) + 2*J := by
    exact_mod_cast (@Nat.lt_div_mul_add (n*i) (2*J) (by omega)).le
  have high : (Interlace.mesh n J (i+1):ℝ) * (2*(J:ℝ)) ≤ (n:ℝ)*(i+1) := by
    exact_mod_cast Nat.div_mul_le_self (n*(i+1)) (2*J)
  unfold step
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : (0:ℝ) < 2*J)]
  linarith only [low,high]

theorem step_sum (n : ℕ) (hj : 0 < J) :
    ∑ i ∈ range J, step n J i = ((n/2:ℕ):ℝ) := by
  unfold step
  rw [sum_range_sub (fun i => (Interlace.mesh n J i:ℝ)),mesh_end n J hj]
  simp [Interlace.mesh]

def total (a b : ℝ) (n J : ℕ) : ℝ :=
  ∑ i ∈ range J, cost a b (n/2) (Interlace.mesh n J i) (Interlace.mesh n J (i+1))

theorem total_eq (a b : ℝ) (n : ℕ) (hj : 0 < J) :
    total a b n J =
    ∑ i ∈ range J, a*b*step n J i*((step n J i)^2-1)/3 := by
  refine sum_congr rfl fun i hi => ?_
  exact cost_eq a b (mesh_mono n J (Nat.le_succ i))
    ((mesh_mono n J (mem_range.mp hi : i+1 ≤ J)).trans_eq (mesh_end n J hj))

theorem total_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < n) (hj : 0 < J) :
    total a b n J ≤ Batch.coreRate (a*b/6) J n * (n:ℝ)^3 := by
  let C : ℝ := a*b*(1 + (n:ℝ)/(2*J))^2/3
  have hc : 0 ≤ C := by unfold C; positivity
  rw [total_eq a b n hj]
  calc
    _ ≤ ∑ i ∈ range J, C * step n J i := by
      apply sum_le_sum
      intro i _
      obtain ⟨hs,ht⟩ := step_bound n hj i
      have he : step n J i ^ 2 - 1 ≤ (1 + (n:ℝ)/(2*J))^2 :=
        (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1)).trans (pow_le_pow_left₀ hs ht 2)
      refine le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a*b*step n J i))
        (by norm_num : (0:ℝ) ≤ 3)) ?_
      unfold C
      exact le_of_eq (by ring)
    _ = C * ((n/2:ℕ):ℝ) := by rw [← mul_sum, step_sum n hj]
    _ ≤ C * ((n:ℝ)/2) := by
      apply mul_le_mul_of_nonneg_left _ hc
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      exact_mod_cast Nat.div_mul_le_self n 2
    _ = Batch.coreRate (a*b/6) J n * (n:ℝ)^3 := by
      unfold C Batch.coreRate
      field_simp
      ring

end
end Global366.LevelClip
open Global366.LevelClip
#print axioms step_bound
#print axioms step_sum
#print axioms total_eq
#print axioms total_bound
