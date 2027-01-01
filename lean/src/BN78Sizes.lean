import BN78Mean

namespace Erdos366.AgreeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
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
open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.RecursiveGate
open Erdos366.GateHeat hiding ambient
open Erdos366.FreshGate (ambient)
open Erdos366.SupplyGate (one_step)
variable {β γ : Type} {tag : β → Sector} {k : ℕ}
    {m : β → ℕ} {J : Sector} {s : Tree β Unit} {R δ : ℝ}
    {l : Layout ambient J k}

/-- Each letter has the share of a single leaf. This includes a branch
of depth smaller than the tree depth. -/
theorem counts (a : Indexed l tag m s) (i : β) :
    m i ≤ k ∧ k ≤ 2 ^ Erdos366.SiteGate.depth (plan l) * m i := by
  induction a with
  | tip => simp [plan,Erdos366.SiteGate.depth]
  | @fork B C J n j g l r β γ ρ _ _ tag m s t b c d L H =>
    let D := max (Erdos366.SiteGate.depth (plan l)) (Erdos366.SiteGate.depth (plan r))
    change m i ≤ 2*n ∧ 2*n ≤ 2^(D+1) * m i
    rw [pow_succ',mul_assoc]
    obtain ⟨a,rfl⟩ := b.surjective i
    cases a with
    | inl k =>
      have h : m (b (.inl k)) ≤ n ∧ n ≤ 2^Erdos366.SiteGate.depth (plan l)*m (b (.inl k)) := L k
      have e : (2:ℕ)^Erdos366.SiteGate.depth (plan l) ≤ 2^D :=
        Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      exact ⟨h.1.trans (by omega),Nat.mul_le_mul_left 2 (h.2.trans (Nat.mul_le_mul_right _ e))⟩
    | inr k =>
      have h : m (b (.inr k)) ≤ n ∧ n ≤ 2^Erdos366.SiteGate.depth (plan r)*m (b (.inr k)) := H k
      have e : (2:ℕ)^Erdos366.SiteGate.depth (plan r) ≤ 2^D :=
        Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      exact ⟨h.1.trans (by omega),Nat.mul_le_mul_left 2 (h.2.trans (Nat.mul_le_mul_right _ e))⟩

theorem cardinal [Fintype β] (a : Indexed l tag m s) (hk : 0 < k) :
    (Fintype.card β:ℝ) ≤ 2 ^ Erdos366.SiteGate.depth (plan l) := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < k by exact_mod_cast hk)
  have f : ∑ _ : β, (k:ℝ) ≤ ∑ i, (2:ℝ) ^ Erdos366.SiteGate.depth (plan l) * m i := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact_mod_cast (counts a i).2
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
    mass_one a] using f

def share (m : β → ℕ) (k : ℕ) (i : β) := (m i : ℝ) / k

theorem share_bound (a : Indexed l tag m s) (hk : 0 < k) (i : β) :
    1 ≤ 2 ^ Erdos366.SiteGate.depth (plan l) * share m k i := by
  rw [share,← mul_div_assoc,le_div_iff₀ (show (0:ℝ) < k by exact_mod_cast hk),one_mul]
  exact_mod_cast (counts a i).2

theorem share_pos (a : Indexed l tag m s) (hk : 0 < k) (i : β) : 0 < share m k i := by
  have h := share_bound a hk i
  by_contra! he
  exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) he)
    (zero_lt_one.trans_le h)

end
end Erdos366.AgreeGate
