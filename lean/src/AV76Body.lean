import AV76Code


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

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {ι : Type} {h a : ℝ} {r : ℕ}

variable {Y : Type} {v : Y → Vec ι}

/-- Adding a literal tap needs no finite group instance on the target. -/
def raise (Γ : Ctx T P) (a : ℝ) {U : Type} (x : ∀ i, P i → U) :=
  Γ.more (fun i => Body.tap (T.lab i) (up a) (x i))

theorem same_tap (L : PriceModel) {C : Type} [Finite C] [Nonempty C] (s : Plane)
    (hv : Fits v r) (z : C → Y) :
    Body.tap L s (v ∘ z) = Body.tap L s (encode ι r ∘ v ∘ z) :=
  le_antisymm (Body.tap_mono _ _ (fun _ _ e => separates hv _ _ e))
    (Body.tap_mono _ _ (fun _ _ e => congrArg (encode ι r) e))

theorem same_raise (Γ : Ctx T P) (a : ℝ) (hv : Fits v r) (z : ∀ i, P i → Y) :
    raise Γ a (fun i => v ∘ z i) = raise Γ a (fun i => encode ι r ∘ v ∘ z i) := by
  exact congrArg Γ.more (funext fun i => same_tap _ _ hv (z i))

theorem same_supply (Γ : Ctx T P) (a : ℝ) (hv : Fits v r) (z : ∀ i, P i → Y) :
    Γ.At (X := fun _ => Vec ι) (fun _ => up a) (fun i => v ∘ z i) ↔
    Γ.At (X := fun _ => Digits ι r) (fun _ => up a) (fun i => encode ι r ∘ v ∘ z i) :=
  iff_of_eq (congrArg Γ.Free (funext fun i => same_tap _ _ hv (z i)))

variable {U : Type} [Finite U] [AddCommGroup U]

theorem attach_equiv (Γ : Ctx T P) (a : ℝ) (x : ∀ i, P i → U) :
    (raise Γ a x).Iso (Γ.att (X := fun _ => U) (Raw.tap (fun _ => up a)) x)
      (fun _ => Equiv.prodPUnit _) := by
  refine ⟨.of_forall fun _ _ _ _ => ⟨And.left,fun h => ⟨h,Env.rel_refl⟩⟩,
    .of_forall fun _ => ?_⟩
  simp only [raise,Ctx.att_b,Ctx.more_b,Raw.tap,Raw.ofBody,Body.comap_add,
    Body.comap_tap]
  rfl

omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] in
theorem iso_list (q : List (Request T P)) {e : ∀ i, D i ≃ Q i} (he : Δ.Iso Ξ e)
    (j : ∀ i, Q i → P i) :
    sequential q Ξ (fun i => j i ∘ e i) = sequential q Δ j := by
  by_cases h : q = []
  · subst q; rfl
  obtain ⟨a,ha⟩ := package_list q h
  rw [ha,ha]
  exact he.inc a.probe (fun i => a.port i ∘ j i)

end
end Erdos366.Literal
