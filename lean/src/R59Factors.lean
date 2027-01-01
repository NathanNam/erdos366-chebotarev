import R59Factor

namespace Erdos366.Rear
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I D K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {Z : I → Type} {B : I → Finset Plane}

theorem all_equal_iff (g : D ≃ (∀ i, Z i)) (x : Space D Z B) :
    (∀ i p q, separate g B x i p = separate g B x i q) ↔
    (∀ i j, x.2 i j = g x.1.1 i) ∧ x.1.1 = x.1.2 := by
  constructor
  · intro he
    exact ⟨fun i j => he i (some (some j)) none,
      g.injective (funext fun i => he i none (some none))⟩
  · rintro ⟨hc,he⟩ i p q
    have hm (u : Legs (B i)) : separate g B x i u = g x.1.1 i := by
      rcases u with (_ | (_ | j))
      · rfl
      · exact congrArg (fun d => g d i) he.symm
      · exact hc i j
    exact (hm p).trans (hm q).symm

theorem standard_product [Fintype I] (g : D ≃ (∀ i, Z i)) (K : Type) [Field K]
    (x : Space D Z B) :
    standard g B K Finset.univ x =
      tpi (fun i => shared (Legs (B i)) (Z i) K) (separate g B x) := by
  by_cases hall : ∀ i p q, separate g B x i p = separate g B x i q
  · obtain ⟨hc,he⟩ := (all_equal_iff g x).mp hall
    rw [standard, ite_eq_left (fun i _ => hc i),wire, ite_eq_left he, tpi_apply]
    exact (Finset.prod_eq_one (fun i _ => ite_eq_left (hall i))).symm
  · have hn := mt (all_equal_iff g x).mpr hall
    push Not at hall
    obtain ⟨i,p,q,hpq⟩ := hall
    rw [tpi_apply,Finset.prod_eq_zero (Finset.mem_univ i)
      (ite_eq_right (fun h => hpq (h p q)))]
    simp only [standard, Finset.mem_univ, forall_const, wire]
    split_ifs <;> first | rfl | exact (hn ⟨by assumption,by assumption⟩).elim

end
end Erdos366.Rear
