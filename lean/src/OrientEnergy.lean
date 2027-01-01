import OrientIntegrated

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
  {M N : ℕ}

variable (T : Slots K M) {D : Mesh} {x y : Prof K}

/-- The existing noncontact terms of mesh energy. -/
def background (D : Mesh) (q : Prof K) :=
  D.A q + fieldDisc K/2 * R2 q + B q * R q / (Module.finrank ℚ K:ℝ)

/-- No arithmetic contact kernel or prism occurs on this side. -/
def explicitPair (D : Mesh) (x y : Prof K) :=
  (background D (x+y) - background D x - background D y -
    ∑' p, primeMix T D x y p) / 2

theorem pol_explicit (hs : LabelProfile T x) (hx : D.Step x) (hy : D.Step y) :
    pol D x y = explicitPair T D x y := by
  rw [explicitPair,(hasSum_mix T hs hx hy).tsum_eq]
  unfold pol Mesh.value background
  ring

theorem pol_wave (d : Pulse M) (X : ℝ)
    (hd : D.Step (T.wave d X)) (hy : D.Step y) :
    pol D (T.wave d X) y = explicitPair T D (T.wave d X) y := by
  exact pol_explicit T (fun u => T.wave_sided d X u) hd hy

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms pol_explicit
#print axioms pol_wave
