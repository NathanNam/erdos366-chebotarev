import BC78Ring

namespace Erdos366.GateExpansion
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
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I J B C : Sector} {H : ℝ}
variable {tag : Bool → Sector} {c : Bool → ℝ} {k : ℕ}
    {K D ε ρ h Z s : ℝ} {p : ℕ × ℕ}

def fork (tag : Bool → Sector) (J : Sector) : Tree Bool Unit :=
  .node J () (.leaf (tag false) false) (.leaf (tag true) true)

def bill (h : ℝ) (k : ℕ) (K s : ℝ) := h + ((1-(k:ℝ)/K)-1)*s + |s|

theorem afford (hz : 0 ≤ Z) (hs : Z ≤ s) (ep : ε ≤ ρ) (eh : h ≤ (ρ-ε)*Z)
    (ho : Situated I (fork tag J)) (cap : Budget (fork tag J) c (slot p) k K D ε ρ) :
    bill h k K s ≤ heat (tag false) J (tag true)
      (temperatures c (slot p) s K D false) (temperatures c (slot p) s K D true) := by
  change bill h k K s ≤ treeLevel (temperatures c (slot p) s K D) (fork tag J)
  obtain ⟨w,r,eq⟩ := (route_min ho (temperatures c (slot p) s K D)).1
  rw [← eq]
  unfold temperatures
  rw [route_translate r]
  have hm := margin (hz.trans hs) (within_budget ho r cap)
  unfold bill
  linarith only [hm,eh,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ep)]

theorem allowance {V : Type} {d : Bool → V → ℕ} {v : V} {L : List (ℕ × ℕ)}
    (cap : Limits (fork tag J) c k K D ε ρ)
    (hlen : ∀ i, (d i v:ℝ) = c i*K)
    (hp : p ∈ offTerms degree (independentChoice d v slot) k L) :
    Budget (fork tag J) c (slot p) k K D ε ρ := by
  rw [show degree = indexSum slot from (funext slot_total).symm] at hp
  exact off_budget cap hlen hp

end
end Erdos366.GateExpansion
