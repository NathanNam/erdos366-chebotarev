import BM78Warm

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
open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.RecursiveGate
open Erdos366.GateHeat hiding ambient
open Erdos366.FreshGate (ambient)
variable {β : Type} [inst : Fintype β] {tag : β → Sector} {k : ℕ}
    {m : β → ℕ} {J : Sector} {s : Tree β Unit} {R δ : ℝ}

/-- Equal lengths at each fork count a parent's length once, including
in unbalanced shapes. The angular mass estimate is needed only at tips. -/
theorem leaf_mass {l : Layout ambient J k} (q : Scale R δ)
    (p : Facing δ (pivot J) J) (e : |pivot J| + space δ (plan l) ≤ R*δ)
    (x : Directed δ l) (a : Indexed l tag m s) :
    (∑ b, (m b:ℝ)*(tag b).mass) ≤ (k:ℝ)*((1+slack R δ)*halfWidth δ) := by
  revert inst
  induction a with
  | tip B n h =>
    intro inst
    have he : inst = PUnit.fintype := Subsingleton.elim _ _
    subst inst
    obtain ⟨w,t,u,z⟩ := p
    have f : |pivot B| ≤ R*δ := by simpa [space,plan,Erdos366.SiteGate.depth] using e
    have g := (z.band q f (by simpa only [abs_zero] using q.pos.le) t u).mass
    simpa using mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) n)
  | @fork B C J n j g l r β γ ρ _ _ tag m s t b c d L H =>
    intro inst
    obtain ⟨_,⟨pl,el⟩,pr,er⟩ := descend q p (plan l) (plan r) e x.1 x.2.1
    have u := L pl el x.2.2.1
    have v := H pr er x.2.2.2
    rw [← Equiv.sum_comp b (fun i => (m i:ℝ)*(tag i).mass), Fintype.sum_sum_type]
    refine (add_le_add u v).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)

end
end Erdos366.SupplyGate
