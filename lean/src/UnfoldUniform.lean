import UnfoldTransfer
import UnfoldStatement

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1100
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

open Sink Sink.Exchange Read366 Profile366

/-- There is no dependence on the chosen cover, even on input parameters
that do not arise from powerful numbers. -/
theorem side_prime (A : ℤ) : SideAt A ↔ PrimeLimits := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨max 194 b,?_⟩
    intro P hP hp
    have hl : 193 < P := (le_max_left 194 b).trans hP
    obtain ⟨R,hR⟩ := Actual.complex_marks A
    have hz := zeta_eq hexRoot_coords.1 hexRoot_coords.2
    obtain ⟨F,ff,nf,gf,_,_,_,hf,_,_⟩ :=
      common_field A P (by omega) R hR hexRoot hz
    obtain ⟨W⟩ := slots_of_enlarged hp hl hf
    exact to_table W (hb P ((le_max_right _ _).trans hP) hp F hf W)
  · rintro ⟨b,hb⟩
    exact ⟨b,fun P hP hp _ _ _ _ _ W => from_table W (hb P hP hp)⟩

theorem side_constant (A B : ℤ) : SideAt A ↔ SideAt B :=
  (side_prime A).trans (side_prime B).symm

theorem uniform_iff : Census.Pivot.limitsInput ↔ PrimeLimits := by
  constructor
  · intro h
    exact (side_prime _).mp (h (2^61) (by decide) (by decide))
  · exact fun h a _ _ => (side_prime _).mpr h

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.side_prime
#print axioms Reflection.side_constant
#print axioms Reflection.uniform_iff
