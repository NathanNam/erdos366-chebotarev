import CM11Final
namespace Erdos366.RestoreGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.SplitDigits Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.BaseChange Erdos366.ReadingGate
open OAI.NumberTheory.Transcendence.Tensor
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]

/-- Each pair denotes a concrete request and its upper price. -/
theorem run_bound (l : List (Request T P × ℝ))
    (Δ : Ctx T Q) (j : ∀ i, Q i → P i)
    (h : ∀ {A : α → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
      (Ξ : Ctx T A) (k : ∀ i, A i → Q i), Δ.Ext Ξ k → ∀ a ∈ l,
      Ξ.inc a.1.probe (fun i => a.1.port i ∘ j i ∘ k i) ≤ Asymptotic.const u a.2) :
    sequential (l.map Prod.fst) Δ j ≤ Asymptotic.const u (l.map Prod.snd).sum := by
  induction l generalizing Q with
  | nil => simp [sequential]
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,map_add,sequential]
    apply add_le_add (h Δ (fun _ => id) (Ctx.ext_refl _) a (List.mem_cons_self ..))
    refine ih _ _ ?_
    intro A _ _ Ξ k e b hb
    exact h Ξ _ ((Δ.att_ext a.1.probe (fun i => a.1.port i ∘ j i)).trans e) b
      (List.mem_cons_of_mem _ hb)

/-- Read the enlarged list first. Only the restoration list is priced here. -/
theorem after_bound (q : List (Request T P)) (l : List (Request T P × ℝ))
    (Δ : Ctx T Q) (j : ∀ i, Q i → P i)
    (h : ∀ {A : α → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
      (Ξ : Ctx T A) (k : ∀ i, A i → Q i), Δ.Ext Ξ k →
      (∀ b ∈ q, Ξ.Supplies b.probe (fun i => b.port i ∘ j i ∘ k i)) →
      ∀ a ∈ l, Ξ.inc a.1.probe (fun i => a.1.port i ∘ j i ∘ k i) ≤
        Asymptotic.const u a.2) :
    sequential (q ++ l.map Prod.fst) Δ j ≤ sequential q Δ j +
      Asymptotic.const u (l.map Prod.snd).sum := by
  induction q generalizing Q with
  | nil =>
    rw [List.nil_append,sequential,zero_add]
    exact run_bound l Δ j (fun Ξ k e => h Ξ k e (by simp))
  | cons b q ih =>
    rw [List.cons_append,sequential,sequential,add_assoc]
    refine add_le_add le_rfl (ih _ _ ?_)
    intro A _ _ Ξ k e sup
    refine h Ξ _ ((Δ.att_ext b.probe (fun i => b.port i ∘ j i)).trans e) ?_
    intro a ha
    rcases List.mem_cons.mp ha with eq|mem
    · subst a
      exact (Δ.supplies_att b.probe (fun i => b.port i ∘ j i)).ext e
    · exact sup a mem

end
end Erdos366.RestoreGate
