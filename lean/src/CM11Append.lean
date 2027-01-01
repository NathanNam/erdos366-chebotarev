import CM11Loaded
namespace Erdos366.SplitDigits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val

open Erdos366.BaseChange Erdos366.ReadingGate Erdos366.RegisterGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q : α → Type}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]

/-- After the actual successive attachments, adding a supplied request
costs exactly zero. The starting assignment can itself be an extension. -/
theorem free_after (q : List (Request T P)) (b : Request T P)
    (Δ : Ctx T Q) (j : ∀ i, Q i → P i)
    (sup : ∀ {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      (Ξ : Ctx T D) (k : ∀ i, D i → Q i), Δ.Ext Ξ k →
      (∀ a ∈ q, Ξ.Supplies a.probe (fun i => a.port i ∘ j i ∘ k i)) →
      Ξ.Supplies b.probe (fun i => b.port i ∘ j i ∘ k i)) :
    sequential (q ++ [b]) Δ j = sequential q Δ j := by
  induction q generalizing Q with
  | nil =>
    simp only [List.nil_append,sequential,add_zero]
    exact (sup Δ (fun _ => id) (Ctx.ext_refl _) (by simp)).inc
  | cons a q ih =>
    rw [List.cons_append,sequential,sequential]
    let y := fun i => a.port i ∘ j i
    have e := Δ.att_ext a.probe y
    have ha := Δ.supplies_att a.probe y
    refine congrArg (_ + ·) (ih _ _ ?_)
    intro D _ _ Ξ k h s
    apply sup Ξ _ (e.trans h)
    intro c hc
    rcases List.mem_cons.mp hc with eq|mem
    · subst c
      exact ha.ext h
    · exact s c mem

end
end Erdos366.SplitDigits
