import BR78Finish

namespace Erdos366.LetterPrice
open Finset NumberField Erdos366.RingGate Erdos366.CollisionGate Erdos366.BatchGate
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {E : Type} [Field E] [NumberField E]

theorem half (m : ℕ) : ((m/2:ℕ):ℝ) ≤ m := by
  exact_mod_cast Nat.div_le_self m 2

/-- A single field constant, uniform in the alphabet, box and matrix sizes. -/
theorem field_constant (E : Type) [Field E] [NumberField E] :
    ∃ K : ℝ, 1 < K ∧ (∀ σ : E →+* ℂ, mass σ ≤ K) ∧
      ∀ b p : ℕ, boxCost E b p ≤ (b:ℝ) * (p:ℝ)^2 * K^2 := by
  let S := ∑ σ : E →+* ℂ, (mass σ)^2
  have hs : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hK : Real.sqrt S ≤ 2 + Real.sqrt S := by linarith
  refine ⟨2 + Real.sqrt S, by linarith [Real.sqrt_nonneg S], ?_, ?_⟩
  · intro σ
    apply le_trans _ hK
    apply Real.le_sqrt_of_sq_le
    exact single_le_sum (f := fun τ : E →+* ℂ => (mass τ)^2)
      (fun _ _ => sq_nonneg _) (mem_univ σ)
  · intro b p
    calc
      boxCost E b p = (b:ℝ) * ((p/2:ℕ):ℝ)^2 * (Real.sqrt S)^2 := by
        rw [Real.sq_sqrt hs, mul_assoc]
        unfold boxCost S
        simp only [mul_pow, mul_sum]
      _ ≤ (b:ℝ) * (p:ℝ)^2 * (2 + Real.sqrt S)^2 := by
        have := half p
        gcongr

theorem centered_le {K : ℝ} (hk : 1 < K) (hm : ∀ σ : E →+* ℂ, mass σ ≤ K)
    (m : ℕ) (σ : E →+* ℂ) : ((m/2:ℕ):ℝ) * mass σ ≤ m*K :=
  (mul_le_mul_of_nonneg_left (hm σ) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (half m) (by linarith))

theorem coordinate {K : ℝ} (hk : 1 < K) (hm : ∀ σ : E →+* ℂ, mass σ ≤ K)
    (p H : ℕ) (R : ℝ) (σ : E →+* ℂ) :
    ceilingAt p H R σ ≤ H * (max R (p*K) + K) := by
  rw [ceilingAt, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (max_le_max le_rfl (centered_le hk hm p σ))
    (Nat.cast_nonneg _)) (centered_le hk hm H σ)

theorem matrix {K : ℝ} (hk : 1 < K) (hm : ∀ σ : E →+* ℂ, mass σ ≤ K)
    {b A p : ℕ} {M : Matrix (Fin b) (Fin b) (𝓞 E)} (h : MatrixBounds A p M)
    (i j) (σ : E →+* ℂ) : ‖σ (M i j)‖ ≤ (A:ℝ)*p*K := by
  rw [← Nat.cast_mul]
  exact (h.2 i j σ).trans (centered_le hk hm (A*p) σ)

theorem decay {p : ℕ} (hp : 1 ≤ p) :
    Real.exp (-(4 * Real.log (p:ℝ))) * (p:ℝ)^2 ≤ 1 := by
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have h0 : 0 < (p:ℝ) := by linarith
  rw [Real.exp_neg, show (4:ℝ) = ↑(4:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log h0,
    inv_mul_le_iff₀ (by positivity), mul_one]
  exact pow_le_pow_right₀ h1 (by decide)

/-- The expected square bound spends at most 2z on the logarithmic radius. -/
theorem error {K R z : ℝ} {b p H : ℕ} (hk : 1 < K)
    (cost : ∀ q : ℕ, boxCost E b q ≤ (b:ℝ)*(q:ℝ)^2*K^2)
    (hb : 1 ≤ b) (hp : 1 ≤ p) (hz : 0 < z) (scale : Real.sqrt b * K ≤ R*z) :
    limitSq E p b H R (4 * Real.log p) ≤ ((H:ℝ)*R*Real.exp (2*z))^2 := by
  have hk0 : 0 < K := by linarith
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast hb
  have hRz : 0 < R*z := lt_of_lt_of_le (by positivity) scale
  have hR : 0 < R := pos_of_mul_pos_left hRz hz.le
  have aux (q : ℕ) : boxCost E b q ≤ (q:ℝ)^2 * (R*z)^2 := by
    calc
      _ ≤ (b:ℝ) * (q:ℝ)^2 * K^2 := cost q
      _ = (q:ℝ)^2 * (Real.sqrt b * K)^2 := by
        rw [mul_pow, Real.sq_sqrt hb0.le]
        ring
      _ ≤ _ := by gcongr
  have small : Real.exp (-(4*Real.log p)) * boxCost E b p ≤ (R*z)^2 := by
    refine (mul_le_mul_of_nonneg_left (aux p) (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (sq_nonneg _) (decay hp)
  have main : Real.sqrt (R^2 + Real.exp (-(4*Real.log p)) * boxCost E b p) ≤ R + R*z := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [mul_nonneg hR.le hRz.le]⟩
  have last : Real.sqrt (boxCost E b H) ≤ (H:ℝ)*(R*z) := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow]; exact aux H⟩
  unfold limitSq
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (H:ℝ)*(R+R*z) + H*(R*z) :=
      add_le_add (mul_le_mul_of_nonneg_left main (Nat.cast_nonneg _)) last
    _ = (H:ℝ)*R*(2*z+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)

end
#print axioms half
#print axioms field_constant
#print axioms centered_le
#print axioms coordinate
#print axioms matrix
#print axioms decay
#print axioms error
end Erdos366.LetterPrice
