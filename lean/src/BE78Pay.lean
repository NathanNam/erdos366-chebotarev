import BE78Recover

namespace Erdos366.ForestGate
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
variable {α β δ V : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I B C J : Sector} {v : V} {d : β → V → ℕ}
    {k : ℕ} {K D ε ρ h Z s : ℝ} {c : β → ℝ} {tag : β → Sector} {l r : Tree β δ}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {t : ∀ i, R i} {q : ∀ i, R i →+* F i}
variable {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Δ : Ctx T Q} {j : ∀ i, Q i → P i}
    {A : V → Type} {e : ∀ i, P i → ∀ b, Words A (d b)}
    {f : ∀ b, ℕ → ∀ i, Words A (d b) → R i}
    {z : ∀ i, P i → R i} {w : ℕ → ∀ i, P i → F i}

omit [∀ i, Finite (F i)] in
theorem pay_sum {H : ℝ} (L : Grid β) (y : Sheet P R L)
    (sur : ∀ i, Function.Surjective (q i)) (md : ∀ i r, q i r = 0 ↔ t i ∣ r)
    (last : ∀ i, t i ^ k ≠ 0) (zero : ∀ i, t i ^ (k+1) = 0)
    (hx : ∀ p ∈ offTerms L.deg L.ok k L.rows,
      (canonical Γ).At (up H) (port Γ (fun i x => y i x p))) :
    Covered Γ H (projected L t y) (residues L q y k) := by
  refine ⟨fun i => injectTop q t k sur md last zero i,injective_top sur md last zero,?_⟩
  apply reflect_tap.mp
  let fn (p : L.key) : (canonical Γ).Val R :=
    fun i x => t i ^ L.deg p * port Γ (fun i u => y i u p) i x
  have he : port Γ (projected L t y - fun i =>
        injectTop q t k sur md last zero i ∘ residues L q y k i) =
      ((offTerms L.deg L.ok k L.rows).map fn).sum := by
    funext i x
    rw [val_sum]
    exact carry L (sur i) (md i) (last i) (zero i) (y i (Internal.World.generic Γ i x))
  rw [he]
  generalize offTerms L.deg L.ok k L.rows = l at hx ⊢
  induction l with
  | nil => exact World.at_zero
  | cons p l ih =>
    rw [List.map_cons,List.sum_cons]
    exact ((hx p List.mem_cons_self).map (fun i r => t i ^ L.deg p * r)).add
      (ih fun j hj => hx j (List.mem_cons_of_mem _ hj))

end
end Erdos366.ForestGate
