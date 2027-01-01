import TailLow
import TailMixed

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open FourierTransform DirichletCharacter
open scoped ComplexConjugate RealInnerProductSpace
variable {M : ℕ} [NeZero M]

open Weighted93 Global366.PulsePNT
variable {s : ℕ → ℝ → Prop}

theorem fixed_pair_sum (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (hg : TableStep M grid (tableBit s)) :
    orientedValue M (fullPulse d) (tableBit s) + orientedValue M (tableBit s) (fullPulse d) =
      -2 * fixedTarget d s := by
  rw [orientedValue,orientedValue,← sum_add_distrib,fixedTarget,mul_sum]
  apply sum_congr rfl
  intro χ _
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hi := (mixed_transfer hm hl χ d (ready_test s hg)).2.1
  have hj := mixed_reverse hm hl χ d s hg
  rw [← integral_add hi hj,primeValue, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  exact freq_sum χ (fullPulse d) (tableBit s) ξ

theorem fixed_easy (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (hg : TableStep M grid (tableBit s)) :
    orientedValue M (fullPulse d) (tableBit s) =
      lowValue d s - tableB M (tableBit s) * pulseR d := by
  rw [← low_pair hm hl d s hg]
  change _ = ∫ w, ∑ χ : DirichletCharacter ℂ M, mixedTime χ d (tableBit s) w
  rw [integral_finsetSum,orientedValue]
  · exact sum_congr rfl fun χ _ => (mixed_transfer hm hl χ d (ready_test s hg)).2.2.symm
  · exact fun χ _ => (mixed_transfer hm hl χ d (ready_test s hg)).1

def reverseArithmetic (d : Pulse M) (s : ℕ → ℝ → Prop) :=
  centerValue d s + (-Real.eulerMascheroniConstant * tableR M (tableBit s) -
    testMoment M (tableBit s))/2 - pulseB d * tableR M (tableBit s)

theorem fixed_residual (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (hg : TableStep M grid (tableBit s)) :
    2 * (arithmeticValue d s - fixedTarget d s) =
      orientedValue M (tableBit s) (fullPulse d) - reverseArithmetic d s := by
  have h := fixed_pair_sum hm hl d hg
  rw [fixed_easy hm hl d hg] at h
  unfold arithmeticValue reverseArithmetic
  linear_combination -h

def ReverseIdentity (m : ℕ) [NeZero m] : Prop :=
  ∀ (d : Pulse m) (g : ℕ → ℝ → Prop), TableStep m grid (tableBit g) →
    orientedValue m (tableBit g) (fullPulse d) = reverseArithmetic d g

theorem fixed_reverse_iff (hm : M.Prime) (hl : 2 < M) :
    FixedIdentity M ↔ ReverseIdentity M := by
  constructor
  · intro h d g hg
    have he := fixed_residual hm hl d hg
    rw [h d g hg] at he
    linarith
  · intro h d g hg
    have he := fixed_residual hm hl d hg
    rw [h d g hg] at he
    linarith

theorem large_reverse : Large FixedIdentity ↔ Large ReverseIdentity :=
  large_congr _ _ fixed_reverse_iff

theorem prime_reverse : PrimeLimits ↔ PNT ∧ Large ReverseIdentity := by
  rw [prime_after_two,large_reverse]

theorem from_reverse (hc : PositiveComparison) (hp : PNT) (hr : Large ReverseIdentity)
    (scan : Predecessors200) : ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_fixed hc hp (large_reverse.mpr hr) scan

#check fixed_easy
#check fixed_residual
#check prime_reverse
#check from_reverse

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms fixed_pair_sum
#print axioms fixed_easy
#print axioms reverseArithmetic
#print axioms fixed_residual
#print axioms ReverseIdentity
#print axioms fixed_reverse_iff
#print axioms large_reverse
#print axioms prime_reverse
#print axioms from_reverse
