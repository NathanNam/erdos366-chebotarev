import CorrSpectral

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M : ℕ} {D : Mesh} {i j : ℕ}

open Weighted93

/-- No cutoff, mesh, or sequence occurs in this remaining identity. -/
def UncutArch : Prop :=
  ∀ (M : ℕ) [NeZero M], 193 < M → M.Prime → ∀ d : Pulse M,
    (∀ e : Pulse M, SpectralIdentity M (fullPulse d) (fullPulse e)) ∧
    (∀ s : ℕ → ℝ → Prop, TableStep M grid (tableBit s) →
      SpectralIdentity M (fullPulse d) (tableBit s))

theorem uncut_iff : UncutArch ↔ TwoArch ∧ FixedArch := by
  constructor
  · intro h
    constructor
    · intro m _ hl hp
      exact (two_iff (by omega : 2 < m)).mpr (fun d => (h m hl hp d).1)
    · intro m _ hl hp
      exact (fixed_iff (by omega : 2 < m)).mpr (fun d => (h m hl hp d).2)
  · rintro ⟨h₁,h₂⟩ m _ hl hp d
    have hm : 2 < m := by omega
    exact ⟨(two_iff hm).mp (h₁ m hl hp) d, (fixed_iff hm).mp (h₂ m hl hp) d⟩

theorem from_uncut (hc : PositiveComparison) (ha : UncutArch)
    (hp : TwoContact) (fp : FixedContact) (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_mellin hc (uncut_iff.mp ha).1 hp (uncut_iff.mp ha).2 fp scan

#check both_limits
#check uncut_iff
#check from_uncut

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms UncutArch
#print axioms uncut_iff
#print axioms from_uncut
