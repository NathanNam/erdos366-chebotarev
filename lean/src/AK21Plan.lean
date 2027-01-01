import AJ21Basis
import R18Uniform

namespace Erdos366.ManyBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.HeadBlock Erdos366.TwoBlocks
variable {p : Nat.Primes} {E ι : Type} [Field E] {k m n : ℕ} {S : Type} [CommRing S]

/-- Length and total width index the actual concatenation. Individual widths
may be zero. The weights are fixed before choosing any offsets. -/
inductive Plan : ℕ → ℕ → Type
  | one {n : ℕ} (w : Fin n → ℝ) : Plan 1 n
  | snoc {k m n : ℕ} (P : Plan k m) (w : Fin n → ℝ) : Plan (k+1) (m+n)

def shifted : {k m : ℕ} → Plan k m → (ℕ → ℝ) → Fin m → ℝ
  | _, _, .one w, t => fun i => t 0 + w i
  | _, _, .snoc (k := h) P w, t => Fin.append (shifted P t) (fun j => t h + w j)

abbrev UnitBasis (S : Type) [CommRing S] (n : ℕ) := {X : Mat n S // IsUnit X}

def Bases (S : Type) [CommRing S] : {k m : ℕ} → Plan k m → Type
  | _, _, .one (n := n) _ => UnitBasis S n
  | _, _, .snoc (n := n) P _ => Bases S P × UnitBasis S n

def assemble : {k m : ℕ} → (P : Plan k m) → Bases S P → UnitBasis S m
  | _, _, .one _, X => X
  | _, _, .snoc P _, X =>
    ⟨two (assemble P X.1).val X.2.val, two_unit _ _ (assemble P X.1).property X.2.property⟩

def frame (P : Plan k m) (φ : S →+* (prism p).R E) (X : Bases S P) :=
  outside φ (assemble P X).val (assemble P X).property

theorem frame_snoc (P : Plan k m) (w : Fin n → ℝ) (φ : S →+* (prism p).R E)
    (X : Bases S P) (Y : UnitBasis S n) :
    frame (P.snoc w) φ (X,Y) =
      diagonal (frame P φ X) (outside φ Y.val Y.property) :=
  basis_two _ _ (assemble P X).property Y.property φ

end
end Erdos366.ManyBlocks

