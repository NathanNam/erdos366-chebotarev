import AY78Aligned


namespace Erdos366.SharedEval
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
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ Δ Ξ : Ctx T P} {Λ : Ctx T Q} {Ω : Ctx T D}
    {t : ℝ}

/-- Encode the assignment as one additive request without a group
 structure on the alphabet. Its extra seed space is a singleton. -/
def coded (f : ∀ i, P i → Q i) := fun i => Internal.tapCode (f i)

def pinned (Γ : Ctx T P) (f : ∀ i, P i → Q i) : Ctx T (fun i => P i × Unit) :=
  Γ.att (X := fun i => P i → ZMod 2) (Raw.tap 0) (coded f)

omit [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] in
theorem pin_free {f : ∀ i, P i → Q i} (h : Γ.At 0 f) :
    FreePath Γ (pinned Γ f) (fun _ => Prod.fst) 0 := by
  have hs : Γ.Supplies (X := fun i => P i → ZMod 2) (Raw.tap 0) (coded f) :=
    Ctx.supplies_tap.mpr (h.of_factors
      (.of_forall fun _ _ _ e => Internal.tapCode_eq.mpr e))
  have p := FreePath.push (.start (Γ := Γ)) hs
  rw [Raw.tap, Raw.seed_price_ofBody,add_zero] at p
  exact p

theorem pin_ext {f : ∀ i, P i → Q i} {A : ∀ i, Env (Q i)}
    (h : Γ.Local A f) :
    (Ctx.base T A).Ext (pinned Γ f) (fun i => f i ∘ Prod.fst) := by
  refine ⟨h.ext (Ctx.att_ext ..),.of_forall fun i => ?_⟩
  refine ⟨(Γ.b i).comap Prod.fst,?_⟩
  simp only [pinned,Ctx.att_b,Raw.tap,Raw.ofBody,Ctx.base_b,Body.comap_tap,Pi.zero_apply]
  rw [add_comm]
  apply congrArg (· + _)
  exact le_antisymm (Body.tap_mono _ _ fun _ _ e => Internal.tapCode_eq.mpr e)
    (Body.tap_mono _ _ fun x y e => (Internal.tapCode_eq (f := f i) (x := x.1) (x' := y.1)).mp e)

end
end Erdos366.SharedEval
