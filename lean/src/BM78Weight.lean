import BM78Mass

namespace Erdos366.SupplyGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.BinaryGate Erdos366.RecursiveGate
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.VectorGate

variable {V β : Type} [Fintype V] [Fintype β] {F : V → Type}
    [∀ v, Field (F v)] [∀ v, Fintype (F v)] {I J : Sector}
    {tag : β → Sector} {d : β → V → ℕ} {s : Tree β Unit} {n N : V → ℕ}
open Erdos366.JointGate Erdos366.GuardShift 
open Erdos366.FreshGate (ambient)
variable {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {Γ Δ : Ctx T P} {z H h δ : ℝ} {j : ∀ i, P i → ∀ b, Words F (d b)}

variable {S : Shape}

omit [Fintype V] in
theorem log_card (v : V) : 0 ≤ Real.log (Fintype.card (F v)) :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card (F v) from Fintype.card_pos))

theorem weight_nonneg (tag : β → Sector) (F : V → Type)
    [∀ v, Field (F v)] [∀ v, Fintype (F v)] (d : β → V → ℕ) :
    0 ≤ weight tag F d :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (tag k.1).mass_pos.le (log_card (F := F) k.2.1))

theorem group_weight (tag : β → Sector) (F : V → Type)
    [∀ v, Fintype (F v)] (d : β → V → ℕ) :
    weight tag F d =
      ∑ v, (∑ b, (d b v:ℝ)*(tag b).mass) * Real.log (Fintype.card (F v)) := by
  simp only [weight,Fintype.sum_sigma]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (∑ _ : Fin (d b v), (tag b).mass * Real.log (Fintype.card (F v))) = _
  simp [mul_assoc]

theorem weight_bound (a : Aligned S δ J n tag d s)
    (hd : 0 < δ) (ht : δ ≤ threshold (levels S))
    (r : J = Erdos366.FreshGate.strip 0 (halfWidth δ) (by unfold halfWidth; positivity))
    (F : V → Type) [∀ v, Field (F v)] [∀ v, Fintype (F v)] :
    weight tag F d ≤ 101/50 * J.mass * size F n := by
  have q := scales (levels S) hd ht
  have p : Facing δ (pivot J) J ∧ pivot J = 0 := by
    rw [r]
    exact ⟨(start q).1,(start q).2.1⟩
  have c : halfWidth δ ≤ 2*J.mass := by rw [r]; exact half_le q
  have f : (1 + slack (reach (levels S)) δ) * halfWidth δ ≤ 101/50 * J.mass := by
    linarith only [mul_le_mul_of_nonneg_right q.tiny q.widths.1.le,c]
  rw [group_weight,size,Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  obtain ⟨l,e,b,k⟩ := a.2.2.2 v
  have room : |pivot J| + space δ (plan l) ≤ reach (levels S)*δ := by
    rw [p.2,abs_zero,space,← shape_depth,e]
    unfold reach
    linarith
  have m := (leaf_mass q p.1 room b k).trans
    (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg _))
  rw [Nat.card_eq_fintype_card,← mul_assoc,mul_comm (101/50 * J.mass)]
  exact mul_le_mul_of_nonneg_right m (log_card (F := F) v)

end
end Erdos366.SupplyGate
