import BA78Read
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
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {β δ : Type} {I : Sector} {r : Tree β δ}
    {m : δ → ∀ i, G i →+ G i →+ G i}
variable {x y : ∀ i, P i → G i} {J : Sector} {z : β → ∀ i, P i → G i}
    {j : ∀ i, Q i → P i}
variable {δ' : Type} {G' : α → Type} [∀ i, Finite (G' i)] [∀ i, AddCommGroup (G' i)]
    {m' : δ' → ∀ i, G' i →+ G' i →+ G' i} {r' : Tree β δ'} {z' : β → ∀ i, P i → G' i}
    {b : Asymptotic u} {v : ∀ i, Q i → G i} {w : ∀ i, Q i → G' i}
variable {κ : Type} {F F' : κ → α → Type}
    [∀ j i, Finite (F j i)] [∀ j i, AddCommGroup (F j i)]
    [∀ j i, Finite (F' j i)] [∀ j i, AddCommGroup (F' j i)]
    {q : List κ} {a : κ → ℝ}
variable {π : ∀ j i, G i →+ F j i} {π' : ∀ j i, G' i →+ F' j i}
    {p : Asymptotic u} {h Z u₀ : ℝ} {s : κ → ℝ} {hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 1}

/-- Only one realization for the entire list at a specified gradient is required. -/
def Plan (Γ : Ctx T P) (I : Sector) (m : δ → ∀ i, G i →+ G i →+ G i)
    (z : β → ∀ i, P i → G i) (r : Tree β δ) (π : ∀ j i, G i →+ F j i)
    (m' : δ' → ∀ i, G' i →+ G' i →+ G' i) (z' : β → ∀ i, P i → G' i)
    (r' : Tree β δ') (π' : ∀ j i, G' i →+ F' j i) (q : List κ)
    (h : ℝ) (s : κ → ℝ) (Z u₀ : ℝ) :=
  ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
    (Λ : Ctx T Q) (j : ∀ i, Q i → P i) (b : Asymptotic u)
    (v : ∀ i, Q i → G i) (w : ∀ i, Q i → G' i),
    Together Γ I m z r m' z' r' Λ j b v w ∧
    ∀ l ∈ q, Pieces Λ h (s l) Z u₀ (fun i => π l i ∘ v i) (fun i => π' l i ∘ w i)

theorem plan_reads (ho : Ordered I r) (hz : Stocks Γ z r)
    (pos : 0 ≤ Z) (hx : Z ≤ u₀) (a : Plan Γ I m z r π m' z' r' π' q h s Z u₀)
    (first : Reads Γ I m z r π q (heights h s u₀ |u₀|) (heights_le h hs u₀ |u₀|) p) :
    Reads Γ I m' z' r' π' q (heights h s u₀ |u₀|) (heights_le h hs u₀ |u₀|) p := by
  obtain ⟨Q,_,_,Λ,j,b,v,w,both,terms⟩ := a
  exact reads_match ho hz both (fun l hl => pieces_cover pos hx (terms l hl)) first

end
end Erdos366.MatchCarry
