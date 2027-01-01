import JetTable

/-! Summing normalized valuations along a sequence of single-branch reads. -/
namespace Global366.Jet.Table
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
variable {p : Nat.Primes} {F : Fontaine p} {S ι : Type} [CommRing S] {m : ℕ}
variable (B : Table F S ι m)

def discount (i : ι) := 1 / (p.val : ℝ) ^ (B.slot i)

variable [DecidableEq ι]

def cost : (ι → ℕ) → List ι → ℝ
  | _, [] => 0
  | k, i::L => B.discount i * sInf (B.values k i) + cost (bump k i) L

def Attained : (ι → ℕ) → List ι → Prop
  | _, [] => True
  | k, i::L => IsLeast (B.values k i) (sInf (B.values k i)) ∧ Attained (bump k i) L

end
end Global366.Jet.Table
