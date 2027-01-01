import CT11Apply
namespace Erdos366.MarkerFee
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
open scoped Classical BigOperators
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Tensor
open Module Erdos366.FixedTaps WindowPrice
open Erdos366.BillIdentity Erdos366.PacketFamily
open Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.LeafScale
open Erdos366.ShadowGate Erdos366.RestoreGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {E X β K : Type} [Field E] [NumberField E]
    {G n q : ℕ} {A : Env X} {R₀ : K → List (Entry β E)}
    {tag : β → Sector} {c : β → ℝ} {ε ω M H w : ℝ}

theorem batch_positive (G : ℕ) : 0 < batch G := by
  exact_mod_cast Erdos366.LeafScale.batch_pos G

/-- A positive nominal log length suffices, even with no dilation. -/
theorem wide {r : Entry β E} (len : 0 < Real.log (r.hi/r.lo))
    (hc : 0 < c r.leaf) (he : 0 ≤ ε) :
    c r.leaf * r.lo * Real.exp (-ε) < c r.leaf * r.hi * Real.exp ε := by
  have hr : r.lo < r.hi := by
    by_contra! hg
    exact (not_le_of_gt len) (Real.log_nonpos
      (div_nonneg (r.pos.trans_le r.order).le r.pos.le)
      ((div_le_one r.pos).mpr hg))
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hr hc) (Real.exp_pos _)).trans_le
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (mul_nonneg hc.le (r.pos.trans_le r.order).le))

def Widths (G : ℕ) (R₀ : K → List (Entry β E)) (R : List (Entry β E))
    (c : β → ℝ) (ε : ℝ) : Prop :=
  ∀ a, ∀ r ∈ expand (batch G) (R₀ a ++ R),
    c r.1.leaf * r.1.lo * Real.exp (-ε) < c r.1.leaf * r.1.hi * Real.exp ε

theorem widths {R : List (Entry β E)} (pos : ∀ l, 0 < c l) (he : 0 ≤ ε)
    (old : ∀ a, ∀ r ∈ R₀ a, 0 < Real.log (r.hi/r.lo))
    (added : ∀ r ∈ R, 0 < Real.log (r.hi/r.lo)) :
    Widths G R₀ R c ε := by
  intro a r hr
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  apply wide _ (pos _) he
  rcases List.mem_append.mp hv with ho|hn
  · exact old a _ ho
  · exact added _ hn

end
end Erdos366.MarkerFee
