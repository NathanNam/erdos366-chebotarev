import BM78System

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

def mean (x : β → ℝ) : Tree β Unit → ℝ
  | .leaf _ i => x i
  | .node _ _ u v => (mean x u + mean x v)/2

theorem mean_range {a : ℝ} {x : β → ℝ} (h : ∀ i, x i ∈ Set.Icc a (a+1))
    (r : Tree β Unit) : mean x r ∈ Set.Icc a (a+1) := by
  induction r with
  | leaf B i => exact h i
  | node _ _ _ _ u v =>
    rw [mean]
    exact ⟨by linarith [u.1,v.1],by linarith [u.2,v.2]⟩

theorem reindex_level (f : β → γ) (x : γ → ℝ) (s : Tree β Unit) :
    rootSector (rename f s) = rootSector s ∧
    mean x (rename f s) = mean (x ∘ f) s ∧
    treeLevel x (rename f s) = treeLevel (x ∘ f) s := by
  induction s with
  | leaf => exact ⟨rfl,rfl,rfl⟩
  | node _ _ _ _ a b =>
    refine ⟨rfl,?_,?_⟩
    · rw [rename,mean,mean,a.2.1,b.2.1]
    · rw [rename,treeLevel,treeLevel,a.1,b.1,a.2.2,b.2.2]

theorem mean_formula [inst : Fintype β] (a : Indexed l tag m s) (x : β → ℝ) :
    ∑ b, (m b:ℝ)*x b = (k:ℝ)*mean x s := by
  revert inst
  induction a with
  | tip B n h =>
    intro inst
    have e : inst = PUnit.fintype := Subsingleton.elim _ _
    subst inst
    simp [mean]
  | @fork B C J n j g l r β γ ρ _ _ tag m s t b c d L H =>
    intro inst
    rw [← Equiv.sum_comp b (fun i => (m i:ℝ)*x i), Fintype.sum_sum_type,mean,
      (reindex_level (left b) x s).2.1,(reindex_level (right b) x t).2.1]
    refine (congrArg₂ (·+·) (L (x ∘ left b)) (H (x ∘ right b))).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    ring

theorem mass_one [Fintype β] (a : Indexed l tag m s) :
    ∑ b, (m b:ℝ) = (k:ℝ) := by
  have eq : mean (fun _ : β => 1) s = 1 := by
    clear a
    induction s with
    | leaf => rfl
    | node _ _ _ _ i j => rw [mean,i,j]; norm_num
  simpa only [eq,mul_one] using mean_formula a (fun _ => 1)

end
end Erdos366.AgreeGate
