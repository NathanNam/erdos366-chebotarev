import ProgResidual
import ProgTransfer

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Global366.PulsePNT Weighted93

/-- Each side is defined independently. The left side uses only real integrals and
a scalar Euler constant. The right side uses Dirichlet characters and their L-functions. -/
def FixedIdentity (M : ℕ) [NeZero M] : Prop :=
  ∀ (d : Pulse M) (s : ℕ → ℝ → Prop), TableStep M grid (tableBit s) →
    arithmeticValue d s = fixedTarget d s

theorem fixed_split {M : ℕ} [NeZero M] (hm : M.Prime) (hl : 2 < M) :
    FixedValues M ↔ ScalarInput ∧ FixedIdentity M := by
  constructor
  · intro h
    have hs := (existence_iff hm hl).mp (fun d s hg => ⟨_,h d s hg⟩)
    exact ⟨hs,fun d s hg => tendsto_nhds_unique (actual_limit hm hl hs d s hg) (h d s hg)⟩
  · rintro ⟨hs,he⟩ d s hg
    rw [← he d s hg]
    exact actual_limit hm hl hs d s hg

theorem fixed_large : Large FixedValues ↔ ScalarInput ∧ Large FixedIdentity := by
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨p,hp,hm⟩ := Nat.exists_infinite_primes (max 3 b)
    let : NeZero p := ⟨hm.ne_zero⟩
    refine ⟨((fixed_split hm (by omega)).mp (hb p (by omega) hm)).1,max 3 b,?_⟩
    intro m _ h hprime
    exact ((fixed_split hprime (by omega)).mp (hb m (by omega) hprime)).2
  · rintro ⟨hs,b,hb⟩
    refine ⟨max 3 b,?_⟩
    intro m _ h hprime
    exact (fixed_split hprime (by omega)).mpr ⟨hs,hb m (by omega) hprime⟩

theorem prime_decomposition :
    PrimeLimits ↔ Large TwoValues ∧ PNT ∧ Large FixedIdentity := by
  rw [real_iff, fixed_large, scalar_iff_pnt]

theorem from_identity (hc : PositiveComparison) (ht : Large TwoValues)
    (hp : PNT) (hf : Large FixedIdentity) (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_positive hc (prime_decomposition.mpr ⟨ht,hp,hf⟩) scan

#check two_table
#check progression_coeff
#check necessary_unit
#check actual_limit
#check existence_iff_pnt
#check prime_decomposition
#check from_identity

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms FixedIdentity
#print axioms fixed_split
#print axioms fixed_large
#print axioms prime_decomposition
#print axioms from_identity
