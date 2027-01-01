import TailChange
import TailTranslate
import TailConv
import TailRegular
import TailContinue
import TailPole

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open FourierTransform DirichletCharacter
open scoped ComplexConjugate RealInnerProductSpace
variable {M : ℕ} [NeZero M]

/-- The polar subtraction is made at all positive arguments. Both expressions
come from the same clipped integral, on opposite sides of the simple pole. -/
theorem err_symbol (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) : ∀ᵐ t : ℝ, errMellin χ d t =
      mult χ t * componentMellin χ (fullPulse d) t := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let f := fun v => coeff χ (tableSample (fullPulse d) v)
  let h := responseCoeff χ d
  let A := slopeCoeff χ d
  let u := clipped (fun v : ℝ => h v - A * (v:ℂ))
  have hu (s : ℂ) (hs : 0 < s.re) :
      MellinConvergent u (-s) ∧ DifferentiableAt ℂ (mellin u) (-s) := by
    have hi := err_regular hm hl χ d hs
    simp_rw [err_coeff] at hi
    exact hi
  have hz := resp_zero hl χ d
  have hr (s : ℂ) (hs : 1 < s.re) :
      mellin u (-s) + A/(s-1) =
        -(logDeriv (LFunction χ.primitiveCharacter) s) * mellin f (-s) := by
    have hs' := zero_lt_one.trans hs
    exact (pole_high hs hz (hu s hs').1).symm.trans
      (conv_mellin hm hl χ d hs (pulse_regular hm hl χ d hs').1).2
  have ha := continue_eq χ.primitiveCharacter (fun s => mellin f (-s))
    (fun s => mellin u (-s)) A
    (fun _ hs => neg_diff (pulse_regular hm hl χ d hs).2)
    (fun s hs => neg_diff (hu s hs).2) hr
  filter_upwards [ha] with t ht
  have h0 : 0 < (center t).re := by norm_num [center]
  have h1 : (center t).re < 1 := by norm_num [center]
  rw [err_mellin,pulse_mellin]
  exact (pole_low h1 hz (hu _ h0).1).trans ht

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms err_symbol
