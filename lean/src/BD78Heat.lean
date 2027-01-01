import BD78Board

namespace Erdos366.DoubleGate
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
open Erdos366.GateExpansion
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I B J : Sector} {V : Type} {v : V} {d : Fin 3 → V → ℕ}
    {k : ℕ} {K D ε ρ h Z s : ℝ} {c : Fin 3 → ℝ} {tag : Fin 3 → Sector}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {t : ∀ i, R i} {q : ∀ i, R i →+* F i}

def branch (tag : Fin 3 → Sector) (B J : Sector) : Tree (Fin 3) Unit :=
  .node J () (.node B () (.leaf (tag 0) 0) (.leaf (tag 1) 1)) (.leaf (tag 2) 2)

/-- This is the same budget test for all three digits together. -/
theorem room {p : Choice} (hz : 0 ≤ Z) (hs : Z ≤ s)
    (ep : ε ≤ ρ) (eh : h ≤ (ρ-ε)*Z) (ho : Situated I (branch tag B J))
    (cap : Limits (branch tag B J) c k K D ε ρ) (hlen : ∀ l, (d l v:ℝ) = c l*K)
    (hp : p ∈ offTerms total (chooseThree (fun b => d b v)) k (cube k)) :
    bill h k K s ≤ treeLevel (temperatures c (slots p) s K D) (branch tag B J) := by
  rw [← slots_sum,← all_three d v] at hp
  have a := off_budget cap hlen hp
  obtain ⟨w,r,eq⟩ := (route_min ho (temperatures c (slots p) s K D)).1
  rw [← eq]
  unfold temperatures
  rw [route_translate r]
  have hm := margin (hz.trans hs) (within_budget ho r a)
  unfold GateExpansion.bill
  linarith only [hm,eh,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ep)]

def cell (k : ℕ) (W : World T) (a : Fin 3 → ℕ → W.Val R) : W.Val (fun i => Board k (R i)) :=
  fun i r => outer k (fun n => a 0 n i r) (fun n => a 1 n i r)

def Taps (W : World T) (tag : Fin 3 → Sector) (c : Fin 3 → ℝ) (s K D : ℝ)
    (a : Fin 3 → ℕ → W.Val R) :=
  ∀ p : Choice, ∀ l, W.Has
    (Probe.tap (up (temperatures c (slots p) s K D l)) : Probe T (tag l) R)
    (a l (slots p l))

end
end Erdos366.DoubleGate
