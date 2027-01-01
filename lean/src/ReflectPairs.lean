import ReflectTransfer

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
open Filter
open scoped Topology
variable (T : Slots K M)

/-- One fixed binary test per label, retaining the exact pairing.
The compact test in NullPairs originally allowed all automorphisms. -/
def SidePairs : Prop :=
  ∀ (X : ℕ → ℝ) (D : ℕ → Mesh), Tendsto X atTop atTop →
    (∀ n, 192 ≤ X n) → (∀ n, (D n).z 0 = 1) → (∀ n, (D n).z (D n).N = X n) →
    ∀ d : Pulse M, (∀ n, (D n).Step (T.wave d (X n))) →
      (∀ d' : Pulse M, (∀ n, (D n).Step (T.wave d' (X n))) →
        Tendsto (fun n => reflectedPair T (D n) (T.wave d (X n)) (T.wave d' (X n))) atTop (𝓝 0)) ∧
      (∀ s : Aut K → ℝ → Prop, LabelProfile T (bit s) → grid.Step (bit s) →
        (∀ n, (D n).Step (bit s)) →
        Tendsto (fun n => reflectedPair T (D n) (T.wave d (X n)) (bit s)) atTop (𝓝 0))

theorem null_iff_side : NullPairs T ↔ SidePairs T := by
  constructor
  · intro h X D hx hX h0 h1 d hd
    obtain ⟨ha,hb⟩ := h X D hx hX h0 h1 d hd
    constructor
    · intro d' hd'
      exact (ha d' hd').congr' (Eventually.of_forall fun n =>
        wave_reflected T d _ (hd n) (hd' n))
    · intro s _ hg hs
      exact (hb s hg hs).congr' (Eventually.of_forall fun n =>
        wave_reflected T d _ (hd n) (hs n))
  · intro h X D hx hX h0 h1 d hd
    obtain ⟨ha,hb⟩ := h X D hx hX h0 h1 d hd
    constructor
    · intro d' hd'
      exact (ha d' hd').congr' (Eventually.of_forall fun n =>
        (wave_reflected T d _ (hd n) (hd' n)).symm)
    · intro s hg hs
      refine level_limit T s (fun n u => T.wave_sided d (X n) u) hd hs ?_
      exact fun i => hb _ (level_sided T s i) (level_step T s hg i)
        (fun n => level_step T s (hs n) i)

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.null_iff_side
