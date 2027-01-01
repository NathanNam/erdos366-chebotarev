import CO11Targets
namespace Erdos366.LinearGate
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice Erdos366.Projection
open Erdos366.MixedGate Erdos366.RemovalGate
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open scoped Classical
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {α : Type} {u : Ultrafilter α} {T : Series u} {β : Type}
    {I J B C : Sector} {r H : ℝ} {t : Tree β Unit}
variable {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Γ : Ctx T P} {Δ : Ctx T Q}
    {j : ∀ i, Q i → P i} {F : Type} [CommRing F] [Finite F]

variable {O A R K : Type} [CommRing O] [AddCommGroup A] [Module O A]
    [AddCommGroup R] [Module O R]

/-- Recovery has the same requested depth on both sides, however many
packets the linear map uses. The supplied correction works for all maps. -/
theorem recover_test {p : ℕ} (m : β → O) (dv : ∀ l, m l ∣ (p : O))
    {x y : ∀ i, P i → K → R}
    (d : Γ.At (X := fun _ => K → R) (fun _ => up H)
      (fun i b => y i b - weight m t • x i b))
    (ok : Allowed p A) (φ : (K → R) →ₗ[O] A) (le : r ≤ H)
    (nw : Γ.At (X := fun _ => A) (fun _ => up r) (fun i b => φ (y i b))) :
    Γ.At (X := fun _ => A) (fun _ => up r) (fun i b => φ (x i b)) := by
  have dl := d.cool (t := fun _ => up r)
    (.of_forall fun _ s => by simpa only [temp_up] using le)
  apply (nw.pair dl).of_factors
  filter_upwards with i
  intro a b eq
  have h := congrArg φ (congrArg Prod.snd eq)
  change φ (y i a - weight m t • x i a) = φ (y i b - weight m t • x i b) at h
  have e : φ (y i a) = φ (y i b) := congrArg Prod.fst eq
  rw [map_sub,map_sub,map_smul,map_smul,e] at h
  apply cancel_weight ok m dv t
  simpa only [sub_sub_cancel] using congrArg (fun q => φ (y i b) - q) h


end
end Erdos366.LinearGate
