import AV76Body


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

def unitCost (I : Sector) (h : ℝ) {U : Type} (z : X → U) : ℝ :=
  I.width (fun _ => h) * Real.log (Set.range z).ncard

theorem raise_bound [Finite X] [Nonempty X] {U : Type} {z : X → U}
    (hz : A.Typed I z) (hf : Γ.Assigns (X := fun _ => X) (fun _ => A) f) (hh : 0 ≤ h) :
    (raise Γ h (fun i => z ∘ f i)).price - Γ.price ≤ Asymptotic.const u (unitCost I h z) := by
  have a := Internal.Read.tap_ub (X := fun _ => X) (Y := fun _ => U)
    (A := fun _ => A) (I := I) (f := fun _ => z)
    (up h) 0 (.of_forall fun _ => hz) hf
  rw [Internal.Read.realizes_tap _ _ hf,Internal.Read.realizes_tap _ _ hf] at a
  have fz : Γ.At (X := fun _ => U) 0 (fun i => z ∘ f i) :=
    hf.2.map (fun _ => z)
  have base := Ctx.Free.price fz
  simp only [Body.comap_tap,temp_up,temp_zero,sub_zero,max_eq_left hh] at a
  simp only [Pi.zero_apply] at base
  rw [base,sub_self,zero_add] at a
  exact a

/-- The sum over leaf occurrences, with the width evaluated on the
constant height function. Distinct leaves may have different images. -/
def leafBudget (x : β → X → Vec ι) (h : ℝ) : Tree β δ → ℝ
  | .leaf J n => unitCost J h (x n)
  | .node _ _ l r => leafBudget x h l + leafBudget x h r

def addLeaves (f : ∀ i, P i → X) (x : β → X → Vec ι) (h : ℝ) :
    Tree β δ → Ctx T P → Ctx T P
  | .leaf _ n, Γ => raise Γ h (fun i => x n ∘ f i)
  | .node _ _ l r, Γ => addLeaves f x h r (addLeaves f x h l Γ)

theorem leaves_ext (f : ∀ i, P i → X) (x : β → X → Vec ι) (h : ℝ)
    (t : Tree β δ) (Γ : Ctx T P) : Γ.Ext (addLeaves f x h t Γ) (fun _ => id) := by
  induction t generalizing Γ with
  | leaf => exact Γ.more_ext _
  | node _ _ _ _ il ir => exact (il Γ).trans (ir _)

end
end Erdos366.Literal
