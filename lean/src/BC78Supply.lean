import BC78Budget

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
variable {V : Type} {d : Bool → V → ℕ} {v : V} {tag : Bool → Sector} {c : Bool → ℝ}
    {K D ε ρ h Z s : ℝ} {p : ℕ × ℕ}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {t : ∀ i, R i} {k : ℕ} {L M : List ℕ}

def SuppliedDigits (W : World T) (tag : Bool → Sector) (c : Bool → ℝ)
    (s K D : ℝ) (x : Bool → ℕ → W.Val R) :=
  ∀ p : ℕ × ℕ, ∀ l, W.Has
    (Probe.tap (up (temperatures c (slot p) s K D l)) : Probe T (tag l) R)
    (x l (slot p l))

theorem scaled_mask {x : Bool → ℕ → W.Val R}
    (ho : Situated I (fork tag J))
    (hx : SuppliedDigits W tag c s K D x) (t : ∀ i, R i) (p : ℕ × ℕ) :
    Masked W I J (heat (tag false) J (tag true)
      (temperatures c (slot p) s K D false) (temperatures c (slot p) s K D true))
      (scaled W t (x false) (x true) p) := by
  obtain ⟨ty,fy⟩ := World.has_tap.mp (hx p false)
  obtain ⟨tz,fz⟩ := World.has_tap.mp (hx p true)
  exact mask_product ho.2.1 ho.2.2.1 ho.2.2.2 ho.1
    (fun i a b => t i ^ degree p * (a*b)) ty tz fy fz

theorem supplied_off {x : Bool → ℕ → W.Val R}
    (hz : 0 ≤ Z) (hs : Z ≤ s) (ep : ε ≤ ρ) (eh : h ≤ (ρ-ε)*Z)
    (ho : Situated I (fork tag J)) (cap : Limits (fork tag J) c k K D ε ρ)
    (hlen : ∀ i, (d i v:ℝ) = c i*K) (hx : SuppliedDigits W tag c s K D x)
    (t : ∀ i, R i)
    (hp : p ∈ offTerms degree (independentChoice d v slot) k (pairs L M)) :
    Masked W I J (bill h k K s) (scaled W t (x false) (x true) p) :=
  cool_mask ho.1 (afford hz hs ep eh ho (allowance cap hlen hp)) (scaled_mask ho hx t p)

end
end Erdos366.GateExpansion
