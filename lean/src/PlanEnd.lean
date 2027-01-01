import PlanContact

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Weighted93

/-- Keep the existential threshold of the original PrimeLimits, separately for
each kind of test. No archimedean limit is assumed. -/
def EventuallyContact (H : ℕ → TestLaw → Prop) : Prop :=
  ∃ b : ℕ, ∀ (M : ℕ) [NeZero M], b ≤ M → M.Prime → H M (ContactTransfer (M:=M))

theorem eventual_iff (H : ℕ → TestLaw → Prop) (Q : ℕ → Prop)
    (h : ∀ {M : ℕ} [NeZero M], 193 < M → M.Prime →
      (H M (ContactTransfer (M:=M)) ↔ Q M)) :
    EventuallyContact H ↔ ∃ b : ℕ, ∀ M : ℕ, b ≤ M → M.Prime → Q M := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨max 194 b, fun M hM hp => ?_⟩
    let : NeZero M := ⟨hp.ne_zero⟩
    exact (h (by omega) hp).mp (hb M (by omega) hp)
  · rintro ⟨b,hb⟩
    refine ⟨max 194 b, ?_⟩
    intro M _ hM hp
    exact (h (by omega) hp).mpr (hb M (by omega) hp)

theorem two_eventual : EventuallyContact OnTwo ↔ TwoPulseLimits :=
  eventual_iff OnTwo TwoPulseAt two_contact_iff

theorem fixed_eventual : EventuallyContact OnTest ↔ FixedTestLimits :=
  eventual_iff OnTest FixedTestAt fixed_contact_iff

theorem prime_iff_contact :
    PrimeLimits ↔ EventuallyContact OnTwo ∧ EventuallyContact OnTest := by
  rw [two_eventual,fixed_eventual,prime_split]

theorem from_contacts (hc : PositiveComparison) (hp : TwoContact)
    (fp : FixedContact) (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_uncut hc uncut_proved hp fp scan

theorem from_eventual_contacts (hc : PositiveComparison) (hp : EventuallyContact OnTwo)
    (fp : EventuallyContact OnTest) (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_positive hc (prime_iff_contact.mpr ⟨hp,fp⟩) scan

#check label_pair
#check scalar_symbol
#check character_identity
#check uncut_proved
#check arch_both
#check prime_iff_contact
#check from_contacts
#check from_eventual_contacts

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms EventuallyContact
#print axioms eventual_iff
#print axioms two_eventual
#print axioms fixed_eventual
#print axioms prime_iff_contact
#print axioms from_contacts
#print axioms from_eventual_contacts
