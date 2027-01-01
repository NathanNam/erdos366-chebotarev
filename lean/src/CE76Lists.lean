import CD76Final
namespace Erdos366.OmitGate
open Erdos366.MixedGate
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

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
variable {G B : α → Type} [∀ i, AddCommGroup (G i)] [∀ i, AddCommGroup (B i)]
    {J : Sector} {h : ℝ}

/-- Change the input of a projected reading. Its probe and ceiling are unchanged. -/
def via (π : ∀ i, G i →+ B i) (a : Test T B J h) : Test T G J h :=
  ⟨a.F, fun i => (a.ψ i).comp (π i), a.probe, a.bound⟩

def route (π : ∀ i, G i →+ B i) (q : Schedule T P B J h) : Schedule T P G J h :=
  q.map (Sum.map id (via π))

omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] in
theorem requests_via (π : ∀ i, G i →+ B i) (q : Schedule T P B J h)
    (j : ∀ i, Q i → P i) (x : ∀ i, Q i → G i) :
    (route π q).map (sendRequest T j x) =
      q.map (sendRequest T j (fun i => π i ∘ x i)) := by
  rw [route,List.map_map]
  apply List.map_congr_left
  intro a _
  cases a <;> rfl

omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] in
theorem joint_via (π : ∀ i, G i →+ B i) (q : Schedule T P B J h)
    (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (x : ∀ i, Q i → G i) :
    joint (route π q) Δ j x = joint q Δ j (fun i => π i ∘ x i) := by
  unfold joint
  rw [requests_via]

end
end Erdos366.OmitGate
