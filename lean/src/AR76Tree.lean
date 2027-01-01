import AR76Fragment

namespace Erdos366.QuotientTerm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

/-- The labels specify actual input values and biadditive operations.
A label may occur more than once. -/
inductive Tree (β δ : Type) where
  | leaf (B : Sector) (n : β)
  | node (J : Sector) (m : δ) (l r : Tree β δ)

variable {β δ : Type}

def rootSector : Tree β δ → Sector
  | .leaf B _ => B
  | .node J _ _ _ => J

def depth : Tree β δ → ℕ
  | .leaf _ _ => 0
  | .node _ _ l r => max (depth l) (depth r) + 1

def Ordered (I : Sector) : Tree β δ → Prop
  | .leaf B _ => B ≤ I
  | .node J _ l r => J ≤ I ∧ Shares (rootSector l) (rootSector r) J ∧
      Ordered I l ∧ Ordered I r

theorem inside {I : Sector} {t : Tree β δ} (ht : Ordered I t) : rootSector t ≤ I := by
  cases t with
  | leaf => exact ht
  | node => exact ht.1

def Leaves (L : Sector → β → Prop) : Tree β δ → Prop
  | .leaf B n => L B n
  | .node _ _ l r => Leaves L l ∧ Leaves L r

variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]

def Available (W : World T) (x : β → W.Val G) (t : Tree β δ) :=
  Leaves (fun B n => W.Has (Probe.tap 0 : Probe T B G) (x n)) t

def Run (W : World T) (f : δ → ∀ i, G i →+ G i →+ G i) (x : β → W.Val G)
    (P : Sector → W.Val G → W.Val G → Prop) : Tree β δ → W.Val G → Prop
  | .leaf _ n, y => y = x n
  | .node J m l r, y => ∃ a b, Run W f x P l a ∧ Run W f x P r b ∧
      P J (mix W (f m) a b) y

def Realizes (W : World T) (I : Sector) (f : δ → ∀ i, G i →+ G i →+ G i)
    (x : β → W.Val G) :=
  Run W f x (Fragment W I)

def Approx (W : World T) (I : Sector) (f : δ → ∀ i, G i →+ G i →+ G i)
    (x : β → W.Val G) (h : ℝ) :=
  Run W f x (fun J => Piece W I J h)

end
end Erdos366.QuotientTerm
