import AT76Factor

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

variable {ε : Asymptotic u}

omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] in
/-- Pulling a block along the old projection leaves all witnesses intact. -/
theorem block_move {R : α → Type} (j : ∀ i, Q i → P i) (S : Raw T G) (x : ∀ i, P i → G i)
    (c : ∀ i, Body (T.lab i) ((P i × S.Y i) × R i)) :
    moved (T := T) j (block S x c) =
    block S (fun i => x i ∘ j i) (moved (T := T) (fun i z => (j i z.1,z.2)) c) := by
  funext i
  simp only [moved,block,charge,Body.comap_comap,Body.comap_add]
  rfl

theorem budget_step (m : Margin Γ Δ j ε) (e : Γ.Ext Δ j) {S : Raw T G}
    (h : Γ.Supplies S x) :
    Margin (Γ.att S x) (Δ.att S (fun i => x i ∘ j i)) (fun i z => (j i z.1,z.2)) ε := by
  refine ⟨m.1,?_⟩
  intro R _ _ C c h₁ h₂
  obtain ⟨g₁,b₁⟩ := flatten S x C c h₁
  obtain ⟨g₂,b₂⟩ := flatten S (fun i => x i ∘ j i) C _ h₂
  rw [← block_move] at g₂ b₂
  have f := m.2 (fun i => (S.B i).prod (C i)) _ g₁ g₂
  rw [b₁,b₂] at f
  have a := sub_eq_zero.mp h.inc
  have b := sub_eq_zero.mp (h.ext e).inc
  refine le_trans (le_of_eq (congrArg abs ?_)) f
  rw [sub_sub_sub_comm,sub_sub_sub_comm _ Δ.price]
  exact congrArg (_ - ·) (sub_eq_sub_iff_sub_eq_sub.mpr (b.trans a.symm))

theorem under_budget (m : Margin Γ Δ j ε) (q : Request T P) :
    |Δ.inc q.probe (fun i => q.port i ∘ j i) - Γ.inc q.probe q.port| ≤ ε := by
  let S := q.probe
  let x := q.port
  have h : moved (T := T) j (charge S x) = charge S (fun i => x i ∘ j i) := by
    funext i
    rw [moved,charge,Body.comap_comap]
    rfl
  have a : Sep Γ (charge S x) := (Γ.att S x).sep
  have b : Sep Δ (moved (T := T) j (charge S x)) := by
    rw [h]; exact (Δ.att S _).sep
  have f := m.2 S.B _ a b
  rw [h] at f
  unfold Ctx.inc
  rw [sub_sub_sub_cancel_right]
  exact f

end
end Erdos366.TapPrice
