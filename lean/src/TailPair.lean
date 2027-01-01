import TailIdentity

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Weighted93

variable {M : ℕ} [NeZero M]

theorem two_negative (hm : M.Prime) (hl : 2 < M) (d e : Pulse M) :
    twoTarget d e = -totalArch M (fullPulse d) (fullPulse e) := by
  have h := spectral_identity hm (ready_pulse d) (ready_pulse e)
    (controlled_pulse hl d) (controlled_pulse hl e) (common_two hl d e)
  unfold SpectralIdentity at h
  rw [h]
  exact eq_neg_of_add_eq_zero_right (on_components (M:=M) _ _)

def TwoCancellation (m : ℕ) [NeZero m] : Prop :=
  ∀ d e : Pulse m, twoArithmetic d e + totalArch m (fullPulse d) (fullPulse e) = 0

theorem two_cancel_iff (hm : M.Prime) (hl : 2 < M) :
    TwoValues M ↔ TwoCancellation M := by
  rw [two_identity_iff hm hl]
  unfold TwoIdentity TwoCancellation
  simp_rw [two_negative hm hl,eq_neg_iff_add_eq_zero]

theorem two_cancellation : Large TwoValues ↔ Large TwoCancellation :=
  large_congr _ _ two_cancel_iff

theorem two_table_limit (hm : M.Prime) (hl : 2 < M) (X : ℕ → ℝ) (D : ℕ → Mesh)
    (ht : Tendsto X atTop atTop) (hL : ∀ n, 192 ≤ X n) (h0 : ∀ n, (D n).z 0 = 1)
    (h1 : ∀ n, (D n).z (D n).N = X n)
    (d : Pulse M) (hd : ∀ n, TableStep M (D n) (pulseTable d (X n)))
    (e : Pulse M) (he : ∀ n, TableStep M (D n) (pulseTable e (X n))) :
    Tendsto (fun n => tablePair M (D n) (pulseTable d (X n)) (pulseTable e (X n)))
      atTop (𝓝 (totalArch M (fullPulse d) (fullPulse e) + twoArithmetic d e)) := by
  have ha := Corr.two_limit hl X D ht hL h0 h1 d hd e he
  unfold ArchLimit at ha
  apply (ha.add ((two_converges hm hl d e).comp ht)).congr'
  filter_upwards with n
  have hd' := hd n
  have he' := he n
  rw [← h1 n] at hd' he'
  have hp := (two_finite hm hl d e (h0 n) hd' he').2
  rw [h1 n] at hp
  simp only [Function.comp_apply,pulseSeq,pieces,hp]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms two_negative
#print axioms TwoCancellation
#print axioms two_cancel_iff
#print axioms two_cancellation
#print axioms two_table_limit
