import PulseTransport

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

open Weighted93

/-- Two independent limit calculations for each input type. All right-hand sides
use the full prescribed pulse, the primitive character and the same Mellin weight. -/
def TwoArch : Prop :=
  ∀ (M : ℕ) [NeZero M], 193 < M → M.Prime → OnTwo M (ArchTransfer (M:=M))
def TwoContact : Prop :=
  ∀ (M : ℕ) [NeZero M], 193 < M → M.Prime → OnTwo M (ContactTransfer (M:=M))
def FixedArch : Prop :=
  ∀ (M : ℕ) [NeZero M], 193 < M → M.Prime → OnTest M (ArchTransfer (M:=M))
def FixedContact : Prop :=
  ∀ (M : ℕ) [NeZero M], 193 < M → M.Prime → OnTest M (ContactTransfer (M:=M))

theorem two_pulse_of_mellin (ha : TwoArch) (hp : TwoContact) : TwoPulseLimits := by
  refine ⟨194,fun M hl hM => ?_⟩
  let _ : NeZero M := ⟨hM.ne_zero⟩
  exact two_of_transforms (ha M hl hM) (hp M hl hM)

theorem fixed_of_mellin (ha : FixedArch) (hp : FixedContact) : FixedTestLimits := by
  refine ⟨194,fun M hl hM => ?_⟩
  let _ : NeZero M := ⟨hM.ne_zero⟩
  exact test_of_transforms (ha M hl hM) (hp M hl hM)

theorem prime_of_mellin (ha : TwoArch) (hp : TwoContact) (fa : FixedArch) (fp : FixedContact) :
    PrimeLimits :=
  prime_split.mpr ⟨two_pulse_of_mellin ha hp, fixed_of_mellin fa fp⟩

theorem from_mellin (hc : PositiveComparison) (ha : TwoArch) (hp : TwoContact)
    (fa : FixedArch) (fp : FixedContact) (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_positive hc (prime_of_mellin ha hp fa fp) scan

#check two_pulse_of_mellin
#check from_mellin

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.two_pulse_of_mellin
#print axioms Reflection.fixed_of_mellin
#print axioms Reflection.prime_of_mellin
#print axioms Reflection.from_mellin
