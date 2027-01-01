import BM78Supply
import BM78Pay
import BM78List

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

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.BinaryGate Erdos366.RecursiveGate
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.VectorGate

variable {V β : Type} [Fintype V] [Fintype β] {F : V → Type}
    [∀ v, Field (F v)] [∀ v, Fintype (F v)] {I J : Sector}
    {tag : β → Sector} {d : β → V → ℕ} {s : Tree β Unit} {n N : V → ℕ}
open Erdos366.JointGate Erdos366.GuardShift 
open Erdos366.FreshGate (ambient)
variable {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {Γ Δ : Ctx T P} {z H h δ : ℝ} {j : ∀ i, P i → ∀ b, Words F (d b)}

variable {ι : Type} [Fintype ι] {A : β → Type} [∀ b, Fintype (A b)]
    {g : ∀ b, A b → (ι → ℤ)} {out : ∀ b, (ι → ℤ) → Words F (d b)}
    {φ : ∀ _ : α, (ι → ℤ) →+ RawRows F N}

variable {S : Shape} {q : List (Slot n)} 

/-- A global linear envelope, not just an estimate at selected gradients.
No coverage or distinctness is needed for this upper bound. -/
theorem growth (T : Series u) (a : Aligned S δ J n tag d s)
    (hd : 0 < δ) (ht : δ ≤ threshold (levels S))
    (r : J = Erdos366.FreshGate.strip 0 (halfWidth δ) (by unfold halfWidth; positivity))
    (code : Codes g d out) (pad : Pads u g out φ) (hn : ∀ v, n v ≤ N v)
    (hh : 0 ≤ h) (q : List (Slot n)) :
    Growth (request T tag ambient s code φ q h slope slopes)
      (weight tag F d * h) (weight tag F d * (levels S * δ)) := by
  intro z p hp
  obtain ⟨Q,_,_,Λ,j,b,y,f,t,eq⟩ := hp
  have cost := read_eq a.2.2.1 (recovered_inputs T code a.2.1 (le_refl |z|) φ)
    (show request T tag ambient s code φ q h slope slopes z p from
      ⟨Q,_,_,Λ,j,b,y,f,t,eq⟩) f t
  have pos : 0 ≤ h + levels S * (δ*|z|) := by positivity
  have ex := extends_free f
  obtain ⟨Δ,e,k,v,pay⟩ := pay_all ex pos
  have lifted := stable_pull t e
  have yes := supply_all a hd ht r code pad hn (ex.trans e) pay lifted
  rw [← cost,show weight tag F d*h + weight tag F d*(levels S * δ)*|z| =
      weight tag F d * (h + levels S * (δ*|z|)) by ring]
  refine le_trans (list_cost e k _ ?_) v
  intro w hw
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
  exact Ctx.supplies_tap.mpr (yes i)

end
end Erdos366.SupplyGate
