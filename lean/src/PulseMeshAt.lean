import PulseMeshSequence
import PulseSplit

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Reflection
variable {M : ℕ}

theorem fixedAt_unitBand (hM : 2 < M) (h : FixedTestAt M)
    (d : Pulse M) (X : ℕ → ℝ) (hx : Tendsto X atTop atTop) (hX : ∀ n, 192 ≤ X n) :
    ∃ D : ℕ → Mesh, (∀ n, (D n).z 0 = 1) ∧ (∀ n, (D n).z (D n).N = X n) ∧
      (∀ n, TableStep M (D n) (pulseTable d (X n))) ∧
      (∀ n, TableStep M (D n) (tableBit unitBand)) ∧
      Tendsto (fun n => tablePair M (D n) (pulseTable d (X n)) (tableBit unitBand))
        atTop (𝓝 0) := by
  obtain ⟨D,h0,h1,hd,_,hw,_⟩ := two_pulse_sequence hM d d X hX
  exact ⟨D,h0,h1,hd,hw,h X D hx hX h0 h1 d hd unitBand (unitBand_grid _) hw⟩

theorem twoPulseAt_usable (hM : 2 < M) (h : TwoPulseAt M)
    (d d' : Pulse M) (X : ℕ → ℝ) (hx : Tendsto X atTop atTop) (hX : ∀ n, 192 ≤ X n) :
    ∃ D : ℕ → Mesh, (∀ n, (D n).z 0 = 1) ∧ (∀ n, (D n).z (D n).N = X n) ∧
      (∀ n, TableStep M (D n) (pulseTable d (X n))) ∧
      (∀ n, TableStep M (D n) (pulseTable d' (X n))) ∧
      Tendsto (fun n => tablePair M (D n) (pulseTable d (X n)) (pulseTable d' (X n)))
        atTop (𝓝 0) := by
  obtain ⟨D,h0,h1,hd,hd',_,_⟩ := two_pulse_sequence hM d d' X hX
  exact ⟨D,h0,h1,hd,hd',h X D hx hX h0 h1 d hd d' hd'⟩

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
#print axioms fixedAt_unitBand
#print axioms twoPulseAt_usable
