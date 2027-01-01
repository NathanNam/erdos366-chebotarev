import CubeCeiling
import SplitTop
import MixedWindow

namespace CubeTail366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Mixed366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000


open Global366 Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange Weighted93

/-- Arithmetic filters, independent of any short scan or trace inequality. -/
def filters (a : ℕ) : Prop :=
  ((a-1)%9=4 → a < 2^432) ∧
  (∀ u l : ℕ, a=u^3 → u=1+3*l^2 → a<2^396) ∧
  (2^910 ≤ weight a →
    ∃ u : ℕ, Squarefree u ∧ Nat.Coprime u 6 ∧
      ((a=u^3 ∧ ((a-1)%9=0 ∨ (a-1)%9=7) ∧
        (3 ∣ a-1 → ∃ x y : ℕ, 0<x ∧ 1<y ∧ ¬3 ∣ x ∧ ¬3 ∣ y ∧
          (∀ z : ℕ, y ≠ z^2) ∧ u=1+3*x^2*y^3)) ∨
       (a=5^5*u^3 ∧ (a-1)%9=1)))

theorem necessary {n : ℕ} (hn : 0<n)
    (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) : filters (n+1) := by
  unfold filters
  simp only [Nat.add_sub_cancel]
  refine ⟨CubeTail366.ceiling hf hg, fun _ _ he hl => Split366.ceiling hf he hl, ?_⟩
  intro high
  obtain ⟨u,hs,hc,h⟩ := two_shapes hn hf hg high
  refine ⟨u,hs,hc,?_⟩
  rcases h with ⟨hu,hr⟩|h
  · exact .inl ⟨hu,hr,Split366.top_factors hf hu high⟩
  exact .inr h

theorem reduced {n : ℕ} (scan : ShortScan) (hn : 0<n)
    (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    filters (n+1) ∧ 7*2^192 < 6*weight (n+1) ∧ weight (n+1) < 2^912 ∧
    weight (n+1)^10 * (rest (n+1)*tax (n+1) n) < 5*2^9111 ∧
    0.023846 < traceValue (n+1) n :=
  ⟨necessary hn hf hg, Mixed366.window scan hn hf hg⟩

theorem sufficient (scan : ShortScan)
    (hc : ∀ a, Near a → filters a → 7*2^192 < 6*weight a → weight a < 2^912 →
      weight a^10 * (rest a * tax a (a-1)) < 5*2^9111 →
      traceValue a (a-1) ≤ 0.023846) :
    ¬ ∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) := by
  rintro ⟨n,hn,hf,hg⟩
  obtain ⟨h,hw,hu,hb,hv⟩ := reduced scan hn hf hg
  have ha := large_of_weight (show 0 < n+1 by omega) hg (by omega)
  have near := near_of_full ha.le hg (by simpa using hf)
  exact hv.not_ge (by simpa using hc _ near h hw hu (by simpa using hb))

end
end CubeTail366
#print axioms CubeTail366.necessary
#print axioms CubeTail366.reduced
#print axioms CubeTail366.sufficient
