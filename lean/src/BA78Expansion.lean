import BA78Split
import BA78Pieces


namespace Erdos366.MatchCarry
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

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ Δ Ξ : Ctx T P} {Λ : Ctx T Q} {Ω : Ctx T D}
    {t : ℝ}
variable {R k : α → Type} [∀ i, CommRing (R i)] [∀ i, Field (k i)]
    {C : Type} {h s Z u₀ : ℝ}

omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] in
theorem eval_sum (L : List C) (v : C → ∀ i, P i → R i) (i : α) (p : P i) :
    (L.map v).sum i p = (L.map fun a => v a i p).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,← ih]
    rfl

/-- Sufficient input after expanding the root. n a is the sum of the indices,
b a detects independent choices, and r is the lift before scaling by t^(n a). -/
theorem expanded_pieces (q : ∀ i, R i →+* k i) (surj : ∀ i, Function.Surjective (q i))
    (t : ∀ i, R i) (j : ℕ) (mod_t : ∀ i a, q i a = 0 ↔ t i ∣ a)
    (last : ∀ i, t i ^ j ≠ 0) (zero : ∀ i, t i ^ (j+1) = 0)
    (n : C → ℕ) (b : C → Bool) (L : List C) (r : C → ∀ i, P i → R i)
    {x : ∀ i, P i → R i} {y : ∀ i, P i → k i}
    (hx : ∀ i p, x i p = (L.map fun a => t i ^ n a * r a i p).sum)
    (hy : ∀ i p, y i p = ((keepTerms n b j L).map fun a => q i (r a i p)).sum)
    (ht : ∀ a ∈ offTerms n b j L, Discard Γ h s Z u₀ (fun i p => t i ^ n a * r a i p)) :
    Pieces Γ h s Z u₀ x y := by
  let f := fun a i p => t i ^ n a * r a i p
  refine ⟨fun i => truncation (q i) (surj i) (mod_t i) (last i) (zero i),
    (offTerms n b j L).map f,fun i p => (keepTerms n b j L).map fun a => r a i p,?_,?_,?_⟩
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    exact ht a ha
  · intro i p
    rw [hx,eval_sum,List.map_map]
    exact split_terms (zero i) n b L (fun a => r a i p)
  · intro i p
    rw [List.map_map]
    exact hy i p

end
end Erdos366.MatchCarry
