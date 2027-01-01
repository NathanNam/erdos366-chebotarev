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

/-- The same worst-case error bound applies to every real indicator,
including the negative indicators used to define upperWeight. -/
theorem extremes (q : Scale R δ)
    (p : Facing δ (pivot J) J) (e : |pivot J| + space δ (plan l) ≤ R*δ)
    (dir : Directed δ l) (idx : Indexed l tag m s)
    {a : ℝ} (x : β → ℝ) (hx : ∀ i, x i ∈ Set.Icc a (a+1)) :
    |treeLevel x s - mean x s| ≤ (Erdos366.SiteGate.depth (plan l):ℝ)*δ := by
  induction idx with
  | tip => simp [treeLevel,mean,plan,Erdos366.SiteGate.depth]
  | @fork B C J n j g l r β γ ρ _ _ tag m s t b c d L H =>
    obtain ⟨tr,⟨pl,el⟩,pr,er⟩ := descend q p (plan l) (plan r) e dir.1 dir.2.1
    have hl := mean_range (x := x ∘ left b) (fun i => hx (left b i)) s
    have hr := mean_range (x := x ∘ right b) (fun i => hx (right b i)) t
    have diff : |mean (x ∘ left b) s - mean (x ∘ right b) t| ≤ |(1:ℝ)| := by
      rw [abs_one,abs_le]
      constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2]
    obtain ⟨u,v,eq,hit⟩ := (heat_min (B := B) (J := J) (C := C)
      (Or.inl ⟨g.1,g.2.1⟩) (treeLevel (x ∘ left b) s) (treeLevel (x ∘ right b) t)).1
    have ls := reindex_level (left b) x s
    have rs := reindex_level (right b) x t
    rw [treeLevel,mean,ls.1,rs.1,ls.2.1,rs.2.1,ls.2.2,rs.2.2,
      (ordered_index c).1,(ordered_index d).1,← hit]
    let M := max (Erdos366.SiteGate.depth (plan l)) (Erdos366.SiteGate.depth (plan r))
    have m₁ : (Erdos366.SiteGate.depth (plan l):ℝ) ≤ (M:ℝ) := by exact_mod_cast le_max_left _ _
    have m₂ : (Erdos366.SiteGate.depth (plan r):ℝ) ≤ (M:ℝ) := by exact_mod_cast le_max_right _ _
    have f := one_step q tr eq diff
      ((L pl el dir.2.2.1 (x ∘ left b) (fun i => hx (left b i))).trans
        (mul_le_mul_of_nonneg_right m₁ q.pos.le))
      ((H pr er dir.2.2.2 (x ∘ right b) (fun i => hx (right b i))).trans
        (mul_le_mul_of_nonneg_right m₂ q.pos.le))
    change _ ≤ ((M+1:ℕ):ℝ)*δ
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    simpa only [abs_one,mul_one] using f

end
end Erdos366.AgreeGate
