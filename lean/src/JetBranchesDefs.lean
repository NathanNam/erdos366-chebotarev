import ChangeCombined
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Count

/-! A grouped visit to i reads one layer at each branch, in order. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]
variable {H : Frame F S e} {B : Rows F ι m} (C : Extension H B)

def flatList (e : ℕ) (L : List ι) : List (ι × Fin e) :=
  L.flatMap (fun i => (List.finRange e).map (fun g => (i,g)))

def flatValues (k : ι × Fin e → ℕ) (r : ι × Fin e) : Set ℝ :=
  {x | ∃ u : Fin m → S,
    (∀ j : ι × Fin e, (H.branch (B.slot j.1) j.2).ξ ^ k j ∣ Change.dot (C.row j.1 j.2) u) ∧
    C.read r.1 (k r) u r.2 ≠ 0 ∧ ord p (C.read r.1 (k r) u r.2) = x}

variable [DecidableEq ι]
def flatCost : (ι × Fin e → ℕ) → List (ι × Fin e) → ℝ
  | _, [] => 0
  | k, r::L => B.discount r.1 * sInf (flatValues C k r) + flatCost (Rows.inc k r) L

def FlatAttained : (ι × Fin e → ℕ) → List (ι × Fin e) → Prop
  | _, [] => True
  | k, r::L => IsLeast (flatValues C k r) (sInf (flatValues C k r)) ∧
      FlatAttained (Rows.inc k r) L

def branchCount (k : ι → ℕ) (i : ι) (t : ℕ) (j : ι × Fin e) :=
  k j.1 + if j.1 = i ∧ j.2.val < t then 1 else 0

end
end Global366.Jet
