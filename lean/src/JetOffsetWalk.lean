import JetOffset
import JetRestrict

/-! Accumulate the raw lengths and telescope the denominator terms. -/
namespace Global366.Jet.Table
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {p : Nat.Primes} {F : Fontaine p} {S ι : Type} [CommRing S] {m : ℕ}
variable (B : Table F S ι m) [Fintype ι] [DecidableEq ι]

theorem sized_walk_from
    (step : ∀ k i v, IsLeast (B.values k i) (sInf (B.values k i)) →
      RSize F B.up (B.Q k) v →
      RSize F B.up (B.Q (bump k i))
        (v + B.discount i * (sInf (B.values k i) + ord p ((B.pt i).θ (B.den i)))))
    (k l : ι → ℕ) (v : ℝ) (start : RSize F B.up (B.Q k) v)
    (L : List ι) (hc : ∀ j, k j + L.count j = l j) (h : B.Attained k L) :
    RSize F B.up (B.Q l) (v + B.cost k L + B.denCost l - B.denCost k) := by
  induction L generalizing k v with
  | nil =>
    have he : k = l := funext fun j => by simpa using hc j
    subst k
    simpa only [cost,add_zero,add_sub_cancel_right] using start
  | cons i L ih =>
    rw [Attained] at h
    have ht (j : ι) : bump k i j + L.count j = l j := by
      have hh := hc j
      by_cases hj : j = i <;> simp [bump,hj,Ne.symm] at hh ⊢
      all_goals omega
    have hnext := ih _ _ (step k i v h.1 start) ht h.2
    rw [denCost_bump] at hnext
    rw [cost]
    convert hnext using 1
    ring

theorem sized_walk
    (start : RSize F B.up (B.Q 0) 0)
    (step : ∀ k i v, IsLeast (B.values k i) (sInf (B.values k i)) →
      RSize F B.up (B.Q k) v →
      RSize F B.up (B.Q (bump k i))
        (v + B.discount i * (sInf (B.values k i) + ord p ((B.pt i).θ (B.den i)))))
    (l : ι → ℕ) (L : List ι) (hc : ∀ j, L.count j = l j) (h : B.Attained 0 L) :
    RSize F B.up (B.Q l) (B.cost 0 L + B.denCost l) := by
  have hs := B.sized_walk_from step 0 l 0 start L (fun j => by simpa using hc j) h
  simpa only [zero_add,denCost_zero,sub_zero] using hs

end
end Global366.Jet.Table
#print axioms Global366.Jet.Table.sized_walk_from
#print axioms Global366.Jet.Table.sized_walk
