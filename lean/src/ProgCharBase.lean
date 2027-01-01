import ProgBack

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh} {X Y : Profile ℕ}

def coeff {M : ℕ} (χ : DirichletCharacter ℂ M) (x : ℕ → ℝ) : ℂ :=
  (∑ b ∈ Ico 1 M, χ (b : ZMod M) * (x b:ℂ)) / ((M:ℂ)-1)

theorem coeff_principal (hm : M.Prime) (x : ℕ → ℝ) :
    coeff (1 : DirichletCharacter ℂ M) x = (avg M x : ℂ) := by
  unfold coeff avg
  push_cast
  congr 1
  apply sum_congr rfl
  intro b hb
  rw [MulChar.one_apply (unit_multiplier hm (label_ok hb)),one_mul]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms coeff
#print axioms coeff_principal
