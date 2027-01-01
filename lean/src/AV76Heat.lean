import AV76Warm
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

def Raised (Γ : Ctx T P) (f : ∀ i, P i → X) (x : β → X → Vec ι)
    (t : Tree β δ) (h : ℝ) :=
  Leaves (fun _ n => Γ.At (X := fun _ => Vec ι) (fun _ => up h)
    (fun i a => x n (f i a))) t

theorem raised_pull (a : Raised Γ f x t h) (e : Γ.Ext Δ j) :
    Raised Δ (fun i => f i ∘ j i) x t h := by
  induction t with
  | leaf B n =>
    have k : Γ.At (X := fun _ => Vec ι) (fun _ => up h) (fun i z => x n (f i z)) := a
    exact k.ext e
  | node _ _ _ _ il ir => exact ⟨il a.1,ir a.2⟩

theorem raised_hot {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (φ : ∀ i, Vec ι →+ G i)
    (a : Available (canonical Γ) (fun n => image (canonical Γ) (sample Γ f) φ (x n)) t)
    (e : Raised Γ f x t h) :
    Hot (canonical Γ) (fun n => image (canonical Γ) (sample Γ f) φ (x n)) t h := by
  induction t with
  | leaf B n =>
    have k : Γ.At (X := fun _ => Vec ι) (fun _ => up h) (fun i z => x n (f i z)) := e
    have b : (canonical Γ).Has (Probe.tap 0 : Probe T B G)
        (image (canonical Γ) (sample Γ f) φ (x n)) := a
    exact World.has_tap.mpr ⟨b.typed,Internal.World.generic_at
      (k.map (Y := G) (fun i => φ i))⟩
  | node _ _ _ _ il ir => exact ⟨il a.1 e.1,ir a.2 e.2⟩

theorem raise_ext {U : Type} (Γ : Ctx T P) (h : ℝ) (z : ∀ i, P i → U) :
    Γ.Ext (raise Γ h z) (fun _ => id) := Γ.more_ext _

theorem raise_at {U : Type} (Γ : Ctx T P) (h : ℝ) (z : ∀ i, P i → U) :
    (raise Γ h z).At (X := fun _ => U) (fun _ => up h) z := by
  apply Ctx.at_body
  exact .of_forall fun i => le_of_eq (by rw [raise,Ctx.more_b,add_assoc,Body.tap_add_self])

end
end Erdos366.Literal
