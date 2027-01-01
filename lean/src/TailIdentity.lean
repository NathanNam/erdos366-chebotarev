import TailRate

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Weighted93 Global366.PulsePNT

def TwoIdentity (M : ℕ) [NeZero M] : Prop :=
  ∀ d e : Pulse M, twoArithmetic d e = twoTarget d e

theorem two_identity_iff {M : ℕ} [NeZero M] (hm : M.Prime) (hl : 2 < M) :
    TwoValues M ↔ TwoIdentity M := by
  constructor
  · exact fun h d e => tendsto_nhds_unique (two_converges hm hl d e) (h d e)
  · intro h d e
    rw [← h d e]
    exact two_converges hm hl d e

theorem large_congr (F G : ∀ M : ℕ, [NeZero M] → Prop)
    (hf : ∀ {m : ℕ} [NeZero m], m.Prime → 2 < m → (F m ↔ G m)) :
    Large F ↔ Large G := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨max 3 b,?_⟩
    intro m _ h hprime
    exact (hf hprime (by omega)).mp (hb m (by omega) hprime)
  · rintro ⟨b,hb⟩
    refine ⟨max 3 b,?_⟩
    intro m _ h hprime
    exact (hf hprime (by omega)).mpr (hb m (by omega) hprime)

theorem two_large : Large TwoValues ↔ Large TwoIdentity :=
  large_congr _ _ two_identity_iff

theorem prime_identities : PrimeLimits ↔ Large TwoIdentity ∧ PNT ∧ Large FixedIdentity := by
  rw [prime_decomposition,two_large]

theorem from_two_identities (hc : PositiveComparison) (ht : Large TwoIdentity)
    (hp : PNT) (hf : Large FixedIdentity) (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_identity hc (two_large.mpr ht) hp hf scan

theorem one_pulse_iff {M : ℕ} [NeZero M] (hm : M.Prime) (hl : 2 < M) (d : Pulse M) :
    (∀ s, TableStep M grid (tableBit s) → ∃ L : ℝ, Tendsto (testPrime d s) atTop (𝓝 L)) ↔
      PNT := by
  constructor
  · intro h
    obtain ⟨L,hL⟩ := h unitBand (unitBand_grid M)
    exact scalar_iff_pnt.mp (necessary_unit hm hl d hL)
  · exact fun h s hg => ⟨_,actual_limit hm hl (scalar_iff_pnt.mpr h) d s hg⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms TwoIdentity
#print axioms two_identity_iff
#print axioms large_congr
#print axioms two_large
#print axioms prime_identities
#print axioms from_two_identities
#print axioms one_pulse_iff
