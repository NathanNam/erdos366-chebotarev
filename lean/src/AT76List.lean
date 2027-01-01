import AT76Swap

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
open Filter
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}

def EqualPrice (Γ : Ctx T P) (b c : Request T P) :=
  ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Δ : Ctx T Q}
    {j : ∀ i, Q i → P i}, Γ.Ext Δ j →
    Δ.inc b.probe (fun i => b.port i ∘ j i) = Δ.inc c.probe (fun i => c.port i ∘ j i)

def ticket (T : Series u) (x : ∀ i, P i → G i) (a : ℝ) : Request T P :=
  ⟨G, Raw.tap (fun _ => up a), x⟩

theorem substitute (hx : (canonical Γ).At (up h) (port Γ x - port Γ y)) (ha : a ≤ h) :
    EqualPrice Γ (ticket T x a) (ticket T y a) := by
  intro Q _ _ Δ j e
  exact difference (cool_tap hx ha) e

/-- Compare after all other requests. Their fresh variables are independent
of the one singled out. The ports all live on the original variables. -/
theorem first_price {b c : Request T P} (h : EqualPrice Γ b c)
    (e : Γ.Ext Δ j) (l : List (Request T P)) :
    sequential (b::l) Δ j = sequential (c::l) Δ j := by
  by_cases k : l = []
  · subst l
    rw [sequential,sequential,sequential,sequential,h e]
  obtain ⟨d,d'⟩ := package_list l k
  rw [sequential,sequential,d',d']
  have aux (b : Request T P) :
      Δ.inc b.probe (fun i => b.port i ∘ j i) +
        (Δ.att b.probe (fun i => b.port i ∘ j i)).inc d.probe
          (fun i => d.port i ∘ j i ∘ Prod.fst) =
      Δ.inc d.probe (fun i => d.port i ∘ j i) +
        (Δ.att d.probe (fun i => d.port i ∘ j i)).inc b.probe
          (fun i => b.port i ∘ j i ∘ Prod.fst) :=
    Δ.inc_swap _ _ (fun i => b.port i ∘ j i) (fun i => d.port i ∘ j i)
  rw [aux b,aux c]
  exact congrArg (_ + ·) (h (e.trans (Δ.att_ext d.probe (fun i => d.port i ∘ j i))))

theorem joint_price {b c : List (Request T P)} (h : List.Forall₂ (EqualPrice Γ) b c)
    (e : Γ.Ext Δ j) : sequential b Δ j = sequential c Δ j := by
  induction h generalizing Q with
  | nil => rfl
  | @cons a b l r eq _ ih =>
    rw [first_price eq e l,sequential,sequential]
    exact congrArg (_ + ·) (ih (e.trans (Δ.att_ext b.probe (fun i => b.port i ∘ j i))))

end
end Erdos366.TapPrice
