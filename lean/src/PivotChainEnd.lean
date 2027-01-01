import PivotChainUniform
import PivotChainWitness

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census.Pivot
open Chain
variable {I J : Type} {k v : ℕ}

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets _root_.Global366.Change RealLocal
open OAI.NumberTheory.Transcendence.Arith Read366 Profile366 Fontaine93 Weighted93
open LiftChain

/-- All positive even degrees and arbitrary positive round and chain counts. -/
theorem packet_realization [IsGalois ℚ K] (T : Slots K M) {ζ u : K}
    (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) (σ : K →+* ℂ)
    (he : Even n) (hn : 0 < n) (hj : 0 < j) (hk : 0 < k) :
    Realizes T (1-u) (ζ-ζ^2*u)
      (factorHS k (5*Module.finrank ℚ K*j) (Masked.factor K j)) 1 j k n :=
  realizes hz hu σ he hn hj hk (grade T he hj k) (minor_of_shape (shape T n j k))

/-- The packet argument now has no remaining layout or approximation premise. -/
theorem from_sides (hc : LengthComparison)
    (ha : ∀ a : ℕ, 2^60 < a → a < 2^456 → SideAt (-(a:ℤ)))
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_blocks hc ha (fun a _ _ => block_at (-(a:ℤ))) scan

theorem from_null_pairs (hc : LengthComparison)
    (ha : ∀ a : ℕ, 2^60 < a → a < 2^456 → AnalyticAt (-(a:ℤ)))
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_sides hc (fun a hl hu => (side_iff _).mpr (ha a hl hu)) scan

end Census.Pivot
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.Pivot.packet_realization
#print axioms Census.Pivot.from_sides
#print axioms Census.Pivot.from_null_pairs
