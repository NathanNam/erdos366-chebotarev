import PlanMean
import PlanExchange
import PlanOrthTotal

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} [NeZero M] {X Y : Profile ℕ}

/-- Both weights are genuine integrable functions. The equality uses the primitive
gamma factor with the character of the original modulus in the Mellin transform. -/
theorem character_identity (hx : Ready M X) (hy : Ready M Y) (cx : Controlled M X)
    (cy : Controlled M Y) (hc : CommonCuts M X Y) (χ : DirichletCharacter ℂ M) :
    Integrable (fun ξ => archSymbol χ.primitiveCharacter ξ * componentWeight χ X Y ξ) ∧
    charForm χ X Y = archValue χ X Y := by
  have h := mean_rows hx hy cx cy hc χ
  have e := symbol_integral χ (weight_integrable hx hy χ)
    (weight_summable hx hy cx cy hc χ) h.1 h.2
  refine ⟨e.1, ?_⟩
  rw [charForm,archValue,e.2,mass_integral hx hy]

theorem spectral_identity (hm : M.Prime) (hx : Ready M X) (hy : Ready M Y)
    (cx : Controlled M X) (cy : Controlled M Y) (hc : CommonCuts M X Y) :
    SpectralIdentity M X Y := by
  rw [SpectralIdentity,sum_charForm hm]
  exact sum_congr rfl fun χ _ => (character_identity hx hy cx cy hc χ).2


theorem uncut_proved : UncutArch := by
  intro M _ hl hm d
  have h : 2 < M := by omega
  constructor
  · exact fun e => spectral_identity hm (ready_pulse d) (ready_pulse e)
      (controlled_pulse h d) (controlled_pulse h e) (common_two h d e)
  · exact fun s hg => spectral_identity hm (ready_pulse d) (ready_test s hg)
      (controlled_pulse h d) (controlled_test s hg) (common_fixed h d s hg)

theorem arch_both : TwoArch ∧ FixedArch := uncut_iff.mp uncut_proved

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms character_identity
#print axioms spectral_identity
#print axioms uncut_proved
#print axioms arch_both
