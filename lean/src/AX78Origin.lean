import AX78Base


namespace Erdos366.DigitMotion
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

variable {α β V : Type} {u : Ultrafilter α} {T : Series u}
    [Fintype β] [Fintype V] {A : β → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    {k : V → Type} [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)]
    {tag : β → Sector} {d : β → V → ℕ}
variable {ι : Type} {g : ∀ n, A n → Vec ι}
    {readout : ∀ n, Vec ι → Words k (d n)}

def decode (hc : Codes g d readout) : (∀ n, Words k (d n)) ≃ (∀ n, A n) :=
  Equiv.piCongrRight fun n => (Equiv.ofBijective _ (hc n)).symm

omit [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)] in
theorem env_decode (tag : β → Sector) (hc : Codes g d readout) :
    (wordEnv tag k d).IsIso (background A tag) (decode hc) := by
  intro J x y
  constructor
  · intro e n h
    exact congrArg (Equiv.ofBijective _ (hc n)).symm
      (funext fun v => funext fun j => e n v j h)
  · intro e n v j h
    exact congrFun (congrFun ((Equiv.ofBijective _ (hc n)).symm.injective
      (a₁ := x n) (a₂ := y n) (e n h)) v) j

theorem zero_iso (T : Series u) (tag : β → Sector) (hc : Codes g d readout) :
    (letters T tag A).Iso (motion T tag k d 0) (fun _ => decode hc) := by
  rw [base_motion]
  refine ⟨.of_forall fun _ => env_decode tag hc,.of_forall fun i => ?_⟩
  simp only [letters,Ctx.base_b,Body.comap_tap]
  exact le_antisymm (Body.tap_mono _ _ fun _ _ e => (decode hc).injective e)
    (Body.tap_mono _ _ fun _ _ e => congrArg (decode hc) e)

end
end Erdos366.DigitMotion
