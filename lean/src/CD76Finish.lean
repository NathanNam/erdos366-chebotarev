import CD76Family
import CD76Layout
namespace Erdos366.MixedGate
open Erdos366.Projection Erdos366.RegisterGate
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

set_option maxRecDepth 6000
variable {κ β α : Type} [Fintype κ] {u : Ultrafilter α} {T : Series u}
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {t : Tree β Unit} {I : Sector}
    {R X Y ι : κ → Type} [∀ a, Ring (R a)]
    [∀ a, Fintype (X a)] [∀ a, Nonempty (X a)] [∀ a, Fintype (Y a)] [∀ a, Nonempty (Y a)]
    [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    {A : ∀ a, Env (X a)} {B : ∀ a, Env (Y a)} {p : ∀ a, Path (A a) (B a)}
    {x : ∀ a, β → X a → Vec (ι a)} {v : ∀ a, Y a → Vec (ι a)}
    {r : κ → Design} {a₀ : κ → β → ℝ} {S H s h : κ → ℝ}

/-- A single simultaneous installation for a finite family of finite
layouts on the same ordered tree. The inputs may be dependent. For
every finite reduction and every bounded mixed schedule the joint
cost differs from its unique original quote by at most the sum of
the individual installation errors. No joint comparison is assumed. -/
theorem mixed_layouts {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ht : Ordered I t) (basis : ∀ a, Vec (ι a) ≃+ R a)
    (f : ∀ a i, P i → X a)
    (la : ∀ a, Layout I (S a) (H a) (fun _ => Erdos366.QuotientTerm.coordinates (basis a))
      (r a) (x a) t (p a) (v a))
    (hx : ∀ a, Inputs (A a) (x a) (a₀ a) t)
    (hS : ∀ a, 1 ≤ S a) (hH : ∀ a, 0 ≤ H a) (hs : ∀ a, 0 ≤ s a)
    (height : ∀ a, h a * 3^depth t ≤ 3 * (s a * H a))
    (lc : ∀ a, Γ.Local (fun _ => A a) (f a)) (zero : ∀ a, AtZero Γ (f a)) :
    let z := fun a n i w => basis a (x a n (f a i w))
    let e := ∑ a, Erdos366.BaseChange.error u (ι a) t (fun _ => s a) (H a) (S a)
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (y : ∀ a i, Q i → R a),
      Γ.Ext Δ j ∧ Chain Γ Δ j e ∧
      (∀ a, Realized Δ I (fun n i => z a n i ∘ j i) t (h a)
        (Set.range (basis a ∘ v a)) (y a)) ∧
      AllTests Γ I z t h Δ j y e := by
  intro z e
  exact all_tests (Γ := Γ) (I := I) (z := z) (H := h)
    (E := fun a => Erdos366.BaseChange.error u (ι a) t (fun _ => s a) (H a) (S a))
    (B := fun a => Set.range (basis a ∘ v a)) hd ht
    (fun a => available_layout (basis a) (la a) ht (hx a) (hS a) (hH a)
      (lc a) (zero a) (hs a) (height a))

end
end Erdos366.MixedGate
