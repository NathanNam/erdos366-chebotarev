import BB78Discard
import BA78Expansion


namespace Erdos366.GateHeat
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
open Erdos366.SharedEval
open Erdos366.GuardShift
open Erdos366.MatchCarry
variable {α β V : Type} {u : Ultrafilter α} {T : Series u} [Fintype β] [Fintype V]
    {k : V → Type} [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)]
    {tag : β → Sector} {d : β → V → ℕ}
    {B K x : ℝ}
variable {δ C : Type} {r : Tree β δ} {c : β → ℝ} {v : V}
    {n : C → β → ℕ} {j : ℕ} {ε ρ : ℝ} {L : List C}

def indexSum (n : C → β → ℕ) (a : C) := ∑ i, n a i

def independentChoice (d : β → V → ℕ) (v : V) (n : C → β → ℕ) (a : C) :=
  decide (∀ i, n a i < d i v)

structure Limits (r : Tree β δ) (c : β → ℝ) (j : ℕ) (K B ε ρ : ℝ) : Prop where
  length : 0 < K
  bounded : K ≤ B
  positive : ∀ i, 0 < c i
  position : (j:ℝ) < K
  error : loss r c ≤ ε
  small : ε ≤ 1/2
  lower : ρ ≤ 1/B
  higher : ∀ i, ρ ≤ (c i / 2)/B

omit [Fintype V] in
theorem off_budget (cap : Limits r c j K B ε ρ) (hlen : ∀ l, (d l v:ℝ) = c l*K)
    {a : C} (ha : a ∈ offTerms (indexSum n) (independentChoice d v n) j L) :
    Budget r c (n a) j K B ε ρ := by
  have h : indexSum n a < j ∨ (indexSum n a = j ∧ ¬ ∀ i, n a i < d i v) := by
    simpa [independentChoice] using (List.mem_filter.mp ha).2
  have e : indexSum n a ≤ j := h.elim (fun l => l.le) (fun k => k.1.le)
  refine ⟨cap.length,cap.bounded,cap.positive,cap.position,e,cap.error,cap.small,?_⟩
  rcases h with l|⟨_,b⟩
  · exact Or.inl ⟨l,cap.lower⟩
  · obtain ⟨i,h⟩ := not_forall.mp b
    exact Or.inr ⟨i,(hlen i).ge.trans (Nat.cast_le.mpr (le_of_not_gt h)),cap.higher i⟩

end
end Erdos366.GateHeat
