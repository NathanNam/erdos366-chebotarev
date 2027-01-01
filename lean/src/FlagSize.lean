import FlagEnd

/-! Derive the two growth requirements from sizes and input orders.
The original uniform operator estimate would give polynomial HS growth
whenever the number of coordinates is at most quadratic. -/
namespace Global366.SlotEnergy.Component
open GainLink.Packet Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {K P S L : Type} [Field K] [NumberField K] [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {x y : K} {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}

theorem HS_from_operator (r : RowSystem K P S n q f) {Λ : ℝ} (h : OperatorBound r Λ)
    (τ : K →ₐ[ℚ] ℂ) : squareHS r τ ≤ Fintype.card (Coord n S) * Λ^2 := by
  unfold squareHS
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : Coord n S, Λ^2 := by
      refine sum_le_sum fun i _ => ?_
      let w (j : Coord n S) : ℂ := if i = j then 1 else 0
      have hw (j : P) : evalRow r τ w j = euclideanRow (r.packetRows j) τ i := by
        unfold evalRow w
        simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
      have hd : dualSquare w = coordWeight i := by
        rw [dualSquare_eq]
        unfold w
        simp only [apply_ite (fun z : ℂ => ‖z‖),norm_one,norm_zero,ite_pow,one_pow,
          zero_pow (by decide : 2 ≠ 0),mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
      rw [← sum_div]
      apply (div_le_iff₀ (coordWeight_pos i)).mpr
      simpa only [hw,hd] using h.2 τ w
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem mass_one {G : Type} [Fintype G] (D : Mesh) (a : Profile G)
    (ha : D.Step a) (hz : 1 ≤ D.z 0) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ g i, i < D.N → (a g (D.z i) : ℝ) ≤ B) :
    R a ≤ Fintype.card G * B := by
  have hsum : (∑ i ∈ range D.N, (1/D.z i - 1/D.z (i+1))) = 1/D.z 0 - 1/D.z D.N := by
    rw [← neg_sub (1/D.z D.N),← sum_range_sub (fun i => 1/D.z i) D.N,← sum_neg_distrib]
    simp only [neg_sub]
  have hm (i : ℕ) (hi : i ≤ D.N) : 0 < D.z i :=
    D.positive.trans_le (D.increasing.monotoneOn (Nat.zero_le _) hi (Nat.zero_le _))
  unfold R
  calc
    _ ≤ ∑ _g : G, B := by
      refine sum_le_sum fun g _ => ?_
      rw [(step_integral D (fun u => (a g u : ℝ))
        (fun i hi u hu => by rw [ha.on_cell g i hi u hu])
        (fun u hu he => by rw [ha.off_grid g u hu he,Nat.cast_zero])).2]
      calc
        _ ≤ ∑ i ∈ range D.N, B * (1/D.z i - 1/D.z (i+1)) := by
          apply sum_le_sum
          intro i hi
          have hi' := mem_range.mp hi
          have hh := D.increasing.monotoneOn hi'.le (show i+1 ≤ D.N from hi') (Nat.le_succ _)
          exact mul_le_mul_of_nonneg_right (h g i hi')
            (sub_nonneg.mpr (one_div_le_one_div_of_le (hm i hi'.le) hh))
        _ ≤ B := by
          rw [← mul_sum,hsum]
          exact mul_le_of_le_one_right hb ((sub_le_self _ (one_div_nonneg.mpr
            (hm _ le_rfl).le)).trans ((div_le_one D.positive).mpr hz))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

namespace Inputs
variable (D : Inputs x y P S L n)

theorem size_HS {C Λ : ℝ} (hop : OperatorBound D.flag.rows Λ)
    (hsize : (Fintype.card (Coord n S) : ℝ) ≤ (C*n)^2) (τ : K →ₐ[ℚ] ℂ) :
    D.HS2 τ ≤ (C*Λ*n)^2 := by
  refine (HS_from_operator D.flag.rows hop τ).trans ?_
  rw [show C*Λ*n = C*n*Λ by ring,mul_pow]
  exact mul_le_mul_of_nonneg_right hsize (sq_nonneg Λ)

variable [IsGalois ℚ K]

theorem size_mass {B C : ℝ} (hz : 1 ≤ D.mesh.z 0) (hb : 0 ≤ B)
    (hcnt : (Fintype.card P:ℝ) ≤ C*n)
    (hcap : ∀ t g i, i < D.mesh.N → (counts D.marked t g (D.mesh.z i) : ℝ) ≤ B*n) :
    (∑ t, R (counts D.marked t)) ≤ C*B * Module.finrank ℚ K * (n:ℝ)^2 := by
  refine (sum_le_sum fun t _ => mass_one D.mesh _ (D.step t) hz (B*n) (by positivity)
    (hcap t)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card (α:=Aut K),
    IsGalois.card_aut_eq_finrank]
  exact (mul_le_mul_of_nonneg_right hcnt (by positivity :
    0 ≤ (Module.finrank ℚ K:ℝ) * (B*n))).trans (by apply le_of_eq; ring)

end Inputs
end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.HS_from_operator
#print axioms Global366.SlotEnergy.Component.mass_one
#print axioms Global366.SlotEnergy.Component.Inputs.size_HS
#print axioms Global366.SlotEnergy.Component.Inputs.size_mass
