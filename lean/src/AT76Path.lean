import AT76List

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

/-- A finite evaluation. Each fresh block is attached only when its probe
is already supplied. Later inputs can depend on all preceding blocks. -/
inductive FreePath (Γ : Ctx T P) : ∀ {Q : α → Type} [∀ i, Finite (Q i)]
    [∀ i, Nonempty (Q i)], Ctx T Q → (∀ i, Q i → P i) → Asymptotic u → Prop where
  | start : FreePath Γ Γ (fun _ => id) 0
  | push {Q G : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
      [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)] {Δ : Ctx T Q}
      {j : ∀ i, Q i → P i} {b : Asymptotic u} {R : Raw T G} {x : ∀ i, Q i → G i}
      (prev : FreePath Γ Δ j b) (ok : Δ.Supplies R x) :
      FreePath Γ (Δ.att R x) (fun i => j i ∘ Prod.fst) (b + R.seed.price)

variable {b c : Asymptotic u}

theorem extends_free (p : FreePath Γ Δ j b) : Γ.Ext Δ j := by
  induction p with
  | start => exact Γ.ext_refl
  | push _ _ ih => exact ih.trans (Ctx.att_ext ..)

theorem balance (p : FreePath Γ Δ j b) : Δ.price - Γ.price = b := by
  induction p with
  | start => exact sub_self _
  | push _ h ih =>
    rw [← ih, ← sub_eq_zero.mp h.inc]
    abel

theorem compose (p : FreePath Γ Δ j b) (q : FreePath Δ Ξ l c) :
    FreePath Γ Ξ (fun i => j i ∘ l i) (b+c) := by
  induction q with
  | start => rw [add_zero]; exact p
  | push _ h ih => rw [← add_assoc]; exact .push ih h

theorem preserved (p : FreePath Γ Δ j b) (a : Request T P) :
    Δ.inc a.probe (fun i => a.port i ∘ j i) = Γ.inc a.probe a.port := by
  induction p with
  | start => rfl
  | @push Q G _ _ _ _ Δ j b R x _ h ih =>
    exact (h.inc_att a.probe (fun i => a.port i ∘ j i)).trans ih

theorem preserved_list (p : FreePath Γ Δ j b) (a : List (Request T P)) :
    sequential a Δ j = sequential a Γ (fun _ => id) := by
  by_cases e : a = []
  · subst a; rfl
  obtain ⟨d,hd⟩ := package_list a e
  rw [hd,hd]
  exact preserved p d

end
end Erdos366.TapPrice
