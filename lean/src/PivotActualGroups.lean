import PivotActualValues

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 2700
variable {K : Type} [Field K] [NumberField K] {M Z : ℕ} {X : ℝ}

open Census.Pivot Chain
variable (T : Slots K M) (g : Aut K)

/-- The four diagonal groups on the genuine packet index sets. -/
def Populated (X : ℝ) (v : ℕ) : Prop :=
  Nonempty (Fresh (inputs T g X) v) ∧ Nonempty (Feeds (inputs T g X) v) ∧
    Nonempty (Active (target T g) v) ∧ Nonempty (ShortSeeds (inputs T g X) (given T g) v) ∧
    Nonempty (Active (given T g) v)

theorem population (hX : 192 ≤ X) {v : ℕ} (hv : 0 < v) (hv' : v ≤ 2) :
    Populated T g X v := by
  have p := main_values T g hX
  have m := side_values T g hX
  refine ⟨⟨⟨(.inl (mainIx T g,false),0),?_⟩⟩,⟨⟨(mainIx T g,false),?_⟩⟩,
    ⟨⟨.inr (mover g),?_⟩⟩,⟨⟨sideIx T g,?_,?_⟩⟩,⟨⟨mainIx T g,?_⟩⟩⟩
  · change v ≤ inputs T g X (freshIx (.inl (mainIx T g, false)) 0)
    rw [p.first]
    omega
  · change v ≤ inputs T g X (feedIx (mainIx T g) false)
    exact p.upper.symm ▸ hv'
  · change v ≤ (fixedBatch T 2 1).displaced (mover g) g 2
    rw [moved]
    exact hv'
  · rw [m.seed]
    omega
  · rw [m.delivery]
    exact Nat.not_le.mpr hv
  · rw [p.delivery]
    exact hv'

theorem active_drop (hX : 192 ≤ X) :
    missing (inputs T g X) (given T g) 1 (sideIx T g) ∧
    lost (inputs T g X) 1 (sideIx T g) = true ∧
    inputs T g X (feedIx (sideIx T g) true) = 0 := by
  have m := side_values T g hX
  simp [missing,lost,m.seed,m.delivery,m.upper,m.lower]

theorem main_complete (hX : 192 ≤ X) :
    1 ≤ inputs T g X (seedIx (mainIx T g)) ∧
    (∀ b, 1 ≤ inputs T g X (feedIx (mainIx T g) b)) ∧
    1 ≤ given T g (mainIx T g) := by
  have p := main_values T g hX
  refine ⟨?_,?_,?_⟩
  · rw [p.seed]; decide
  · rintro (_|_) <;> simp [p.upper,p.lower]
  · rw [p.delivery]; decide

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
#print axioms population
#print axioms active_drop
#print axioms main_complete
