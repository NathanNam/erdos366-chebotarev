import AT76Budget

namespace Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}

variable {ε b : Asymptotic u} {i : ∀ r, D r → P r}

theorem list_bound (m : Margin Γ Δ j ε) (q : List (Request T P)) :
    |sequential q Δ j - sequential q Γ (fun _ => id)| ≤ ε := by
  by_cases e : q = []
  · subst q; rw [sequential,sequential,sub_self,abs_zero]; exact m.1
  obtain ⟨r,hr⟩ := package_list q e
  rw [hr,hr]
  exact under_budget m r

/-- Evaluate with the same supplied steps on the far side. The error
allowance does not grow with the number of steps. -/
theorem repeat_path (p : FreePath Γ Δ j b) (e : Γ.Ext Ξ i) (m : Margin Γ Ξ i ε) :
    ∃ (U : α → Type) (_ : ∀ a, Finite (U a)) (_ : ∀ a, Nonempty (U a))
      (Λ : Ctx T U) (v : ∀ a, U a → D a) (w : ∀ a, U a → Q a),
      FreePath Ξ Λ v b ∧ Δ.Ext Λ w ∧
      (∀ a, j a ∘ w a = i a ∘ v a) ∧ Margin Δ Λ w ε := by
  induction p with
  | start => exact ⟨_,_,_,Ξ,fun _ => id,i,.start,e,fun _ => rfl,m⟩
  | @push Q G _ _ _ _ Δ j b R x _ h ih =>
    obtain ⟨U,_,_,Λ,v,w,q,g,comm,f⟩ := ih
    refine ⟨_,_,_,_,_,_,.push q (h.ext g),g.att R x,?_,budget_step f g h⟩
    intro a
    funext z
    exact congrFun (comm a) z.1

end
end Erdos366.TapPrice
