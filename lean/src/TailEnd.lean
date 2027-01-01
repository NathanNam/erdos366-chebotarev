import TailMatch
import TailPair
import TailCombine

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Weighted93 Global366.PulsePNT

theorem two_identity {M : ℕ} [NeZero M] (hm : M.Prime) (hl : 2 < M) : TwoIdentity M :=
  fun d e => frequency_value hm hl d e (fun χ => err_symbol hm hl χ d)
    (fun χ => err_symbol hm hl χ e)

theorem two_target_rate {M : ℕ} [NeZero M] (hm : M.Prime) (hl : 2 < M)
    (d e : Pulse M) {R : ℝ} (hR : 192 ≤ R) :
    |twoPrime d e R - twoTarget d e| ≤ (4*Real.log R+6)/R := by
  rw [← two_identity hm hl d e]
  exact two_rate hm hl d e hR

theorem two_values {M : ℕ} [NeZero M] (hm : M.Prime) (hl : 2 < M) : TwoValues M :=
  (two_identity_iff hm hl).mpr (two_identity hm hl)

theorem large_two_values : Large TwoValues :=
  ⟨3,fun _ _ h hm => two_values hm (by omega)⟩

theorem two_pulse_at {M : ℕ} [NeZero M] (hm : M.Prime) (hl : 2 < M) : TwoPulseAt M := by
  intro X D ht hL h0 h1 d hd e he
  have h := two_table_limit hm hl X D ht hL h0 h1 d hd e he
  rw [two_identity hm hl d e,two_negative hm hl d e,add_neg_cancel] at h
  exact h

theorem two_pulse_limits : TwoPulseLimits := by
  refine ⟨3,?_⟩
  intro M h hm
  let : NeZero M := ⟨hm.ne_zero⟩
  exact two_pulse_at hm (by omega)

theorem prime_after_two : PrimeLimits ↔ PNT ∧ Large FixedIdentity := by
  rw [prime_decomposition,and_iff_right large_two_values]

theorem from_fixed (hc : PositiveComparison) (hp : PNT) (hf : Large FixedIdentity)
    (scan : Predecessors200) : ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_identity hc large_two_values hp hf scan

#check response_error
#check two_rate
#check err_symbol
#check two_identity
#check two_target_rate
#check large_two_values
#check two_pulse_limits
#check prime_after_two
#check from_fixed

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms two_identity
#print axioms two_target_rate
#print axioms two_values
#print axioms large_two_values
#print axioms two_pulse_at
#print axioms two_pulse_limits
#print axioms prime_after_two
#print axioms from_fixed
