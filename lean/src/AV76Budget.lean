import AV76Heat
import AV76Bill


namespace Erdos366.Literal
open Erdos366.TapPrice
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

variable {X ι β δ α : Type} {A : Env X} {I : Sector} {h : ℝ}
    {t : Tree β δ} {x : β → X → Vec ι} {a₀ : β → ℝ}
    {u : Ultrafilter α} {T : Series u} {P Q : α → Type} [∀ i, Finite (P i)]
    [∀ i, Nonempty (P i)] [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {f : ∀ i, P i → X} {j : ∀ i, Q i → P i}

theorem leaves_raised (f : ∀ i, P i → X) (x : β → X → Vec ι) (h : ℝ)
    (t : Tree β δ) (Γ : Ctx T P) : Raised (addLeaves f x h t Γ) f x t h := by
  induction t generalizing Γ with
  | leaf B n => exact raise_at Γ h (fun i => x n ∘ f i)
  | node J m l r il ir =>
    exact ⟨raised_pull (il Γ) (leaves_ext f x h r _),ir _⟩

theorem price_leaves [Finite X] [Nonempty X]
    (hf : Γ.Assigns (X := fun _ => X) (fun _ => A) f)
    (hx : Inputs A x a₀ t) (hh : 0 ≤ h) :
    (addLeaves f x h t Γ).price - Γ.price ≤ Asymptotic.const u (leafBudget x h t) := by
  induction t generalizing Γ with
  | leaf B n => exact raise_bound (z := x n) (I := B) hx.1 hf hh
  | node J m l r il ir =>
    have a := il hf hx.1
    have b := ir (hf.ext (leaves_ext f x h l Γ)) hx.2
    rw [leafBudget,map_add,add_comm,addLeaves]
    exact (sub_add_sub_cancel _ _ _).symm.le.trans (add_le_add b a)

theorem already_supplied {U : Type} {z : ∀ i, P i → U} {Λ : Ctx T P}
    (ha : Γ.A = Λ.A) (e : Γ.Ext Λ (fun _ => id))
    (a : Λ.At (X := fun _ => U) (fun _ => up h) z) :
    (raise Γ h z).price ≤ Λ.price := by
  have p : (raise Γ h z).price ≤ (raise Λ h z).price := by
    apply Ctx.price_mono (Γ := raise Γ h z) (Δ := raise Λ h z) ha
    filter_upwards [e.more] with i hi
    obtain ⟨d,hd⟩ := hi
    simp only [raise,Ctx.more_b,hd,Body.comap_id]
    exact add_le_add (Body.le_add ..) le_rfl
  exact p.trans (Ctx.Free.price a).le

theorem leaves_env (f : ∀ i, P i → X) (x : β → X → Vec ι) (h : ℝ)
    (t : Tree β δ) (Γ : Ctx T P) : Γ.A = (addLeaves f x h t Γ).A := by
  induction t generalizing Γ with
  | leaf => rfl
  | node _ _ _ _ il ir => exact (il Γ).trans (ir _)

end
end Erdos366.Literal
