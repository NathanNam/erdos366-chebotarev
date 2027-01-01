import ProgFinite
import BandResidual
import CorrFamily

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Filter MeasureTheory Spectral93 Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Existence of a limit on a single unit-band test gives a common
pairing limit on every compatible mesh sequence, with no value assumption. -/
theorem unit_of_testPrime {M : ℕ} (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    {L : ℝ} (h : Tendsto (testPrime d unitBand) atTop (𝓝 L)) :
    HasBandLimit d (totalArch M (fullPulse d) (tableBit unitBand) + L) := by
  intro X D ht hL h0 h1 hd hw
  have hg := unitBand_grid M
  have ha := fixed_limit hl X D ht hL h0 h1 d hd unitBand hg hw
  unfold ArchLimit at ha
  apply (ha.add (h.comp ht)).congr'
  filter_upwards with n
  have hd' := hd n
  rw [← h1 n] at hd'
  have hp := (test_finite hm hl d unitBand (h0 n) hd' hg (hw n)).2
  rw [h1 n] at hp
  simp only [Function.comp_apply,pulseSeq,pieces,hp]

/-- A single pulse at a single modulus suffices for necessity. -/
theorem necessary_unit {M : ℕ} (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    {L : ℝ} (h : Tendsto (testPrime d unitBand) atTop (𝓝 L)) :
    Global366.PulsePNT.ScalarInput :=
  scalar_iff_pnt.mpr (pnt_of_single_band hm hl d (unit_of_testPrime hm hl d h))

theorem necessary {M : ℕ} [NeZero M] (hm : M.Prime) (hl : 2 < M)
    (h : ∀ (d : Pulse M) (s : ℕ → ℝ → Prop), TableStep M grid (tableBit s) →
      ∃ L : ℝ, Tendsto (testPrime d s) atTop (𝓝 L)) : Global366.PulsePNT.ScalarInput := by
  obtain ⟨L,hL⟩ := h (bandPulse hl) unitBand (unitBand_grid M)
  exact necessary_unit hm hl (bandPulse hl) hL

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms unit_of_testPrime
#print axioms necessary_unit
#print axioms necessary
