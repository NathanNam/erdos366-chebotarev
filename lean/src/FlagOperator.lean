import LiftRows

/-! A weighted Hilbert--Schmidt estimate for the actual packet map.
This gives a finite operator bound from any packet matrix. Its dependence
on packet count and degree still matters for the metric error. -/
namespace Global366.SlotEnergy.Component
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K P S : Type} [Field K] [NumberField K] [Fintype P] [Fintype S]
  {n : ℕ} {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}

def coordWeight : Coord n S → ℝ :=
  Sum.elim (fun i : Fin (n+1) => (n.choose i.val : ℝ)) (fun _ => 1)

omit [Fintype S] in
theorem coordWeight_pos (k : Coord n S) : 0 < coordWeight k := by
  cases k with
  | inl i =>
    change 0 < (n.choose i.val : ℝ)
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
  | inr _ => exact zero_lt_one

theorem dualSquare_eq (w : Coord n S → ℂ) :
    dualSquare w = ∑ i, coordWeight i * ‖w i‖^2 := by
  rw [Fintype.sum_sum_type]
  simp only [coordWeight, Sum.elim_inl, Sum.elim_inr, one_mul, dualSquare]

theorem weighted_cauchy (a w : Coord n S → ℂ) :
    ‖∑ i, a i * w i‖^2 ≤ (∑ i, ‖a i‖^2 / coordWeight i) * dualSquare w := by
  rw [dualSquare_eq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => div_nonneg (sq_nonneg _) (coordWeight_pos i).le
  · exact fun i _ => mul_nonneg (coordWeight_pos i).le (sq_nonneg _)
  · intro i _
    rw [norm_mul,mul_pow,← mul_assoc,div_mul_cancel₀ _ (coordWeight_pos i).ne']

variable (r : RowSystem K P S n q f)
def squareHS (τ : K →ₐ[ℚ] ℂ) : ℝ :=
  ∑ j, ∑ i, ‖euclideanRow (r.packetRows j) τ i‖^2 / coordWeight i

def boundHS : ℝ :=
  max 1 (Real.sqrt (univ.sup' ⟨IsAlgClosed.lift,mem_univ _⟩ (squareHS r)))

theorem from_HS {Λ : ℝ} (hΛ : 1 ≤ Λ) (h : ∀ τ, squareHS r τ ≤ Λ^2) :
    OperatorBound r Λ := by
  refine ⟨hΛ,fun τ w => ?_⟩
  have hw : 0 ≤ dualSquare w := by
    rw [dualSquare_eq]
    exact sum_nonneg fun i _ => mul_nonneg (coordWeight_pos i).le (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h τ) hw)
  rw [squareHS,sum_mul]
  exact sum_le_sum fun j _ => weighted_cauchy (euclideanRow (r.packetRows j) τ) w

theorem operator_bound : OperatorBound r (boundHS r) := by
  refine from_HS r (le_max_left _ _) ?_
  intro τ
  let H := univ.sup' ⟨IsAlgClosed.lift,mem_univ _⟩ (squareHS r)
  have h : squareHS r τ ≤ H := le_sup' (squareHS r) (mem_univ τ)
  have hp : 0 ≤ squareHS r τ :=
    sum_nonneg fun _ _ => sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (coordWeight_pos i).le
  exact h.trans ((Real.sq_sqrt (hp.trans h)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg H) (le_max_right 1 _) 2))

theorem exists_operator_bound : ∃ Λ : ℝ, OperatorBound r Λ := ⟨_,operator_bound r⟩

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.weighted_cauchy
#print axioms Global366.SlotEnergy.Component.from_HS
#print axioms Global366.SlotEnergy.Component.operator_bound
#print axioms Global366.SlotEnergy.Component.exists_operator_bound
