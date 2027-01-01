import BL78Finish

namespace Erdos366.SupplyGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open Erdos366.TapPrice Erdos366.Literal 
variable {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {Γ Δ : Ctx T P} {I : Sector} {a h : ℝ}

/-- Only the extra height is charged. The existing tap at a is free
in this context, including after adjoining earlier raised digits. -/
theorem one_fee {K : Type} [Fintype K] [Nonempty K] {x : ∀ i, P i → K}
    (tx : Γ.Typed I x) (hx : Γ.At (fun _ => up a) x) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    (raise Γ (a+h) x).price - Γ.price ≤
      Asymptotic.const u (I.mass * h * Real.log (Fintype.card K)) := by
  have fa : Γ.Assigns (X := fun _ => K) (fun _ => Env.atom I K) x :=
    ⟨tx.mono fun _ h => Env.local_atom.mpr h,
      hx.cool (.of_forall fun i r => by simpa only [Pi.zero_apply,temp_zero,temp_up] using ha)⟩
  have b := Internal.Read.tap_ub (X := fun _ => K) (Y := fun _ => K)
    (A := fun _ => Env.atom I K) (I := I) (f := fun _ => id)
    (up (a+h)) (up a) (.of_forall fun _ => Env.typed_atom) fa
  rw [Internal.Read.realizes_tap _ _ fa,Internal.Read.realizes_tap _ _ fa] at b
  simp only [Body.comap_tap,Function.id_comp,temp_up,add_sub_cancel_left,max_eq_left hh,Sector.width_const,
    Set.range_id,Set.ncard_univ,Nat.card_eq_fintype_card] at b
  rw [Ctx.Free.price hx,sub_self,zero_add] at b
  exact b

end
end Erdos366.SupplyGate
