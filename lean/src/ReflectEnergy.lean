import ReflectGrid

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

def reflectedPair (D : Mesh) (x y : Prof K) :=
  (archMix T D x y + fieldDisc K/2 * (R2 (x+y) - R2 x - R2 y)
    + (B x * R y + B y * R x) / (Module.finrank ℚ K:ℝ)
    - ∑' p, primeMix T D x y p) / 2

theorem pol_reflected (hs : LabelProfile T x) (hx : D.Step x) (hy : D.Step y) :
    pol D x y = reflectedPair T D x y := by
  rw [pol_explicit T hs hx hy,explicitPair,reflectedPair,← arch_mix T D y hs]
  unfold background
  rw [B_plus _ _ hx hy,R_plus _ _ hx hy]
  ring

theorem wave_reflected (d : Pulse M) (X : ℝ)
    (hd : D.Step (T.wave d X)) (hy : D.Step y) :
    pol D (T.wave d X) y = reflectedPair T D (T.wave d X) y :=
  pol_reflected T (fun u => T.wave_sided d X u) hd hy

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.pol_reflected
#print axioms Reflection.wave_reflected
