import EnergyMesh

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (D : Mesh)

def direct (c : ℕ → ℝ) :=
  (∑ m ∈ range D.N, gridDiag D.z c m) +
  (∑ l ∈ range D.N, ∑ m ∈ range l, gridCross D.z c l m)

def mirror (c d : ℕ → ℝ) :=
  ∑ l ∈ range D.N, ∑ m ∈ range D.N, gridReflect D.z c d l m

def mixed (c d : ℕ → ℝ) := direct D (c+d) - direct D c - direct D d

theorem mirror_expand (a b c d : ℕ → ℝ) :
    mirror D (a+b) (c+d) - mirror D a c - mirror D b d =
      mirror D a d + mirror D b c := by
  simp only [mirror,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
  simp only [gridReflect,reflectionSource,Pi.add_apply]
  ring

theorem label_expand (a b c d : ℕ → ℝ) :
    labelGrid D.N D.z (a+b) (c+d) - labelGrid D.N D.z a c - labelGrid D.N D.z b d =
      mixed D a b - mirror D a d - mirror D b c := by
  change direct D (a+b) - mirror D (a+b) (c+d) - (direct D a - mirror D a c)
    - (direct D b - mirror D b d) = _
  unfold mixed
  linarith only [mirror_expand D a b c d]

theorem mirror_swap (φ : K →+* ℂ) (x y : Aut K → ℕ → ℝ) :
    (∑ g, mirror D (x g) (y (partner φ g))) =
      ∑ g, mirror D (x (partner φ g)) (y g) := by
  let e := (partner_involutive φ).toPerm
  rw [← Equiv.sum_comp e (fun g => mirror D (x g) (y (partner φ g)))]
  refine sum_congr rfl fun g _ => ?_
  change mirror D (x (partner φ g)) (y (partner φ (partner φ g))) = _
  rw [partner_involutive φ g]

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.mirror_expand
#print axioms Reflection.label_expand
#print axioms Reflection.mirror_swap
