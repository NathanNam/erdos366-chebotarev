import Projection78
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Erdos366.CollisionGate
open Erdos366.RingGate.Projection Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {X Y U : Type} [Fintype X] [Fintype Y]

/-- Use a candidate whenever possible. Only missing labels pay for a fallback. -/
theorem fill (a : X → U) (q : U → Y) (good : U → Prop)
    (cost : U → ℝ) (C B : ℝ) (hC : 0 ≤ C)
    (small : ∀ x, good (a x) ∧ cost (a x) ≤ C)
    (fallback : ∀ t, ∃ u, q u = t ∧ good u ∧ cost u ≤ B) :
    ∃ u : Y → U, Function.RightInverse u q ∧ Function.Injective u ∧
      (∀ t, good (u t)) ∧
      (∑ t, cost (u t)) ≤ Fintype.card Y*C + (misses (q ∘ a):ℝ)*B := by
  let bad := fun t => ∀ x, q (a x) ≠ t
  have make (t : Y) :
      ∃ u, q u = t ∧ good u ∧ cost u ≤ C + (if bad t then B else 0) := by
    by_cases h : bad t
    · obtain ⟨u,r,w,k⟩ := fallback t
      exact ⟨u,r,w,by rw [ite_eq_left h]; exact k.trans (le_add_of_nonneg_left hC)⟩
    · obtain ⟨x,hx⟩ := not_forall.mp h
      exact ⟨a x,not_ne_iff.mp hx,(small x).1,by rw [ite_eq_right h,add_zero]; exact (small x).2⟩
  choose u hu hgood hcost using make
  refine ⟨u,hu,Function.RightInverse.injective hu,hgood,?_⟩
  have eq : (∑ t, (if bad t then B else 0)) = (misses (q ∘ a):ℝ)*B := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  refine (sum_le_sum (s := univ) (fun t _ => hcost t)).trans ?_
  rw [sum_add_distrib,eq,sum_const,card_univ,nsmul_eq_mul]

theorem miss_budget {D N k t : ℝ} (d : 0 < D) (k0 : 0 ≤ k)
    (m : k*N ≤ D*(D-1)) (hn : D*Real.exp t ≤ N) : k ≤ D*Real.exp (-t) := by
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos t)]
  apply (mul_le_mul_iff_right₀ d).mp
  calc
    D * (k * Real.exp t) = k * (D * Real.exp t) := by ring
    _ ≤ k*N := mul_le_mul_of_nonneg_left hn k0
    _ ≤ D*(D-1) := m
    _ ≤ D*D := mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) d.le

end
end Erdos366.CollisionGate
