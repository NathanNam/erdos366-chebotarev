import PulseCritical
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

open DirichletCharacter Filter
open scoped ComplexConjugate Topology
variable [NeZero M]

/-- Each v uses a cutoff strictly above v. This keeps the predicate at 1. -/
def fullPulse (d : Pulse M) : Profile ℕ := fun a v => pulseTable d (v+1) a v

def componentMellin (χ : DirichletCharacter ℂ M) (h : Profile ℕ) (t : ℝ) : ℂ :=
  ∫ v in Set.Ioi (0:ℝ),
    ((∑ b ∈ Ico 1 M, χ (b : ZMod M) * (h b v:ℂ)) / ((M:ℂ)-1)) *
      ((v:ℂ) ^ (-center t)) / v

def componentWeight (χ : DirichletCharacter ℂ M) (f g : Profile ℕ) (t : ℝ) : ℝ :=
  (componentMellin χ f t * conj (componentMellin χ g t)).re / (2*Real.pi)

def archValue (χ : DirichletCharacter ℂ M) (f g : Profile ℕ) : ℝ :=
  ∫ t, archSymbol χ.primitiveCharacter t * componentWeight χ f g t

def primeValue (χ : DirichletCharacter ℂ M) (f g : Profile ℕ) : ℝ :=
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  ∫ t, primeSymbol χ.primitiveCharacter t * componentWeight χ f g t

theorem on_components (f g : Profile ℕ) :
    (∑ χ : DirichletCharacter ℂ M, archValue χ f g) +
    (∑ χ : DirichletCharacter ℂ M, primeValue χ f g) = 0 := by
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro χ _
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact integral_cancel χ.primitiveCharacter_isPrimitive (componentWeight χ f g)

/-- One half of the opposite of the zeroth contact. -/
def covPart (M : ℕ) (f g : Profile ℕ) :=
  (Real.log M / 2) * ∫ v in Set.Ioi (0:ℝ),
    (avg M (fun b => (f b v:ℝ) * (g b v:ℝ)) -
       avg M (tableSample f v) * avg M (tableSample g v)) / v^2

def archPart (M : ℕ) (D : Mesh) (f g : Profile ℕ) :=
  tableArch M D f g / 2 + covPart M f g

def primePart (M : ℕ) (D : Mesh) (f g : Profile ℕ) :=
  ((tableB M f * tableR M g + tableB M g * tableR M f) - tableContact M D f g) / 2 -
    covPart M f g

omit [NeZero M] in
theorem pieces (M : ℕ) (D : Mesh) (f g : Profile ℕ) :
    tablePair M D f g = archPart M D f g + primePart M D f g := by
  unfold tablePair archPart primePart
  ring

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.on_components
#print axioms Reflection.pieces
