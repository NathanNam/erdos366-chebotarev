import PivotChainFirst

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census.Pivot
open Chain
variable {I J : Type} {k v : ℕ}

theorem chain_rule (s z : ℕ → ℕ) (w : Line k → ℕ) (v : ℕ)
    (h : ∀ m < 2*k, min (s m) (z m) = s (m+1))
    (hm : ∀ t : Fin (2*k), max (s t.val) (z t.val) = w (some t))
    (hn : s (2*k) = w none) :
    let L := fun t : Fin (2*k) => v ≤ z t.val
    ∃ p : Line k, (∀ t, L t → p ≠ some t) ∧
      (∀ t, (∀ a, p = some a → t < a) → L t) ∧
      ∀ l, v ≤ w l ↔ (∃ t, L t ∧ l = some t) ∨ (v ≤ s 0 ∧ l = p) := by
  let L := fun t : Fin (2*k) => v ≤ z t.val
  obtain ⟨p,hi,hp,he,hf⟩ := first L
  refine ⟨p,hi,hp,?_⟩
  rintro (_|t)
  · rw [← hn,running s z v h _ le_rfl,he]
    simp [eq_comm]
  · rw [← hm t,le_max_iff,running s z v h _ t.isLt.le]
    have he' := hf t
    dsimp only [L] at he'
    rw [← he']
    by_cases h0 : v ≤ z t.val <;> simp [h0]

theorem two_steps (v s h l a m u d : ℕ)
    (h1 : min s h = m) (h2 : max s h = u) (h3 : min m l = a) (h4 : max m l = d) :
    (v ≤ a ↔ v ≤ s ∧ v ≤ h ∧ v ≤ l) ∧
    (v ≤ u ↔ v ≤ h ∨ (v ≤ s ∧ ¬ v ≤ a) ∧ false = decide (v ≤ h)) ∧
    (v ≤ d ↔ v ≤ l ∨ (v ≤ s ∧ ¬ v ≤ a) ∧ true = decide (v ≤ h)) := by
  by_cases hh : v ≤ h
  · rw [decide_eq_true hh]
    simp only [Bool.false_eq_true,eq_self,and_false,and_true,or_false]
    omega
  · rw [decide_eq_false hh]
    simp only [Bool.true_eq_false,eq_self,and_false,and_true,or_false]
    omega

end Census.Pivot
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.Pivot.chain_rule
#print axioms Census.Pivot.two_steps
