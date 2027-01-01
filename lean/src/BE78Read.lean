import BE78Field
import BE78Blocks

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

abbrev Signal (P X : α → Type) := ∀ i, P i → X i

def multiply {X : α → Type} [∀ i, Mul (X i)] (x y : Signal P X) : Signal P X :=
  fun i a => x i a * y i a

def coeff (w₁ w₂ : ℕ → Signal P F) (n : ℕ) : Signal P F :=
  fun i p => convolve n (fun j => w₁ j i p) (fun j => w₂ j i p)

def projected (L : Grid β) (t : ∀ i, R i) (y : Sheet P R L) : Signal P R :=
  fun i p => ringMap L (t i) (y i p)

def residues (L : Grid β) (q : ∀ i, R i →+* F i) (y : Sheet P R L) (n : ℕ) : Signal P F :=
  fun i p => fieldMap L (q i) n (y i p)

def wordAt (k : ℕ) (t : ∀ i, R i) (x : Source β P R) (b : β) : Signal P R :=
  fun i p => ((List.finRange (k+1)).map fun n => t i ^ n.val * x b n.val i p).sum

def leafAt (m : β → ℕ) (q : ∀ i, R i →+* F i) (x : Source β P R)
    (b : β) (n : ℕ) : Signal P F :=
  fun i p => if n < m b then q i (x b n i p) else 0

/-- Ordinary persistent ring and field evaluations. No coordinate array,
expansion identity, discarded reading or price comparison occurs here. -/
def Reads (Γ : Ctx T P) (I : Sector) (k : ℕ) (m : β → ℕ)
    (t : ∀ i, R i) (q : ∀ i, R i →+* F i) (x : Source β P R) :
    Tree β δ → Signal P R → (ℕ → Signal P F) → Prop
  | .leaf _ b, z, w => z = wordAt k t x b ∧ ∀ n ≤ k, w n = leafAt m q x b n
  | .node J _ l r, z, w =>
    ∃ zl wl zr wr, Reads Γ I k m t q x l zl wl ∧ Reads Γ I k m t q x r zr wr ∧
      Follows Γ I J (multiply zl zr) z ∧ ∀ n ≤ k, Follows Γ I J (coeff wl wr n) (w n)

theorem reads_pull {m : β → ℕ} {x : Source β P R}
    (a : Reads Γ I k m t q x r z w) (e : Γ.Ext Δ j) :
    Reads Δ I k m t q (pullX x j) r (fun i => z i ∘ j i) (fun n i => w n i ∘ j i) := by
  induction r generalizing z w with
  | leaf B b =>
    obtain ⟨hz,hw⟩ := a
    refine ⟨?_,fun n hn => ?_⟩
    · rw [hz];rfl
    · dsimp only;rw [hw n hn];rfl
  | node J g l r il ir =>
    obtain ⟨zl,wl,zr,wr,pl,pr,b,u⟩ := a
    exact ⟨_,_,_,_,il pl,ir pr,follows_pull b e,fun n hn => follows_pull (u n hn) e⟩

end
end Erdos366.ForestGate
