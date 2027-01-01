import ClassEnd
import FactorExact
import FactorAll

namespace Factor366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w Y : PadicAlgCl p.val} {d t q g : ℝ} {b : ℕ}

open Mixed366 Global366 Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange Weighted93

theorem high_cost {n : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hi : 2^910 ≤ weight (n+1)) {X : Qbar} {u v : Fin 4 → Qbar}
    (h : Factored X u) (h' : Factored (-X) v) (hx : X^2=((-(n:ℤ):ℤ):Qbar))
    (hp : p.val=2 ∨ p.val=3) (σ : Qbar →+* PadicAlgCl p.val)
    (q : ℝ) (s : Bool × Fin 4 → PadicAlgCl p.val)
    (hs : ∀ i, s i = σ (pair u v i) ∨ s i = (σ (pair u v i))⁻¹) :
    IsGreatest (attainable p q s) (-1) := by
  obtain ⟨_,h2,h3,_⟩ := Mixed366.high_data hf hg hi
  have e : ¬(n%9=4 ∨ 27 ∣ n) := by
    intro hc
    have := Class366.good_cut hn hf hg hc
    omega
  have ha : ¬ p.val ∣ n+1 := by rcases hp with he|he <;> rwa [he]
  have k := exact_away hn hf ha h h' hx σ q s hs
  have z : cap n p = -1 := by rcases hp with he|he <;> norm_num [cap,he,e]
  rwa [z] at k

def filters (a : ℕ) : Prop :=
  Class366.filters a ∧
  (∀ u : ℕ, a=u^3 → primitiveHit (a-1) u) ∧
  (noOdd (a-1) → a<2^452 ∧ weight a<2^911)

theorem necessary {n : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    filters (n+1) := by
  unfold filters
  simp only [Nat.add_sub_cancel]
  exact ⟨Class366.necessary hn hf hg,fun _ he => all_cubes hn hf he,ceiling hn hf hg⟩

theorem sufficient (scan : ShortScan)
    (hc : ∀ a, Near a → filters a → 7*2^192 < 6*weight a → weight a < 2^912 →
      weight a^10 * (rest a * tax a (a-1)) < 5*2^9111 →
      traceValue a (a-1) ≤ 0.023846) :
    ¬ ∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) := by
  rintro ⟨n,hn,hf,hg⟩
  obtain ⟨hw,hu,hb,hv⟩ := Mixed366.window scan hn hf hg
  have ha := large_of_weight (show 0 < n+1 by omega) hg (by omega)
  have near := near_of_full ha.le hg (by simpa using hf)
  exact hv.not_ge (by simpa using hc _ near (necessary hn hf hg) hw hu (by simpa using hb))

end
end Factor366
#print axioms Factor366.high_cost
#print axioms Factor366.necessary
#print axioms Factor366.sufficient
