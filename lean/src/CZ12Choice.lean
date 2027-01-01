import CZ12Transport
import CZ12Logs

namespace Erdos366.RunFactors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

open Real
variable [IsGalois ℚ E] [Fact p.Prime]

/-- Match the desired order of the steps with the complete split fibre.
The product identity holds for the very same generators used at the places. -/
theorem coordinated {ι : Type} [Fintype ι] (order : ι ≃ Gal(E/ℚ))
    (v : PPlace E p) (sp : Split E p) (g : Gal(E/ℚ))
    (pr : (primeAt v g).IsPrincipal) :
    ∃ (a : Multiplier E) (w : ι ≃ PPlace E p) (r : ι → Multiplier E),
      Generates v {g} a ∧ (Algebra.norm ℤ a.value).natAbs = p ∧
      (∀ j, w j = position v g (order j)) ∧
      (∀ j, (r j).value = onInts (order j) a.value) ∧
      (∀ j, Generates (w j) {g} (r j)) ∧
      (∀ j (σ : E →+* ℂ), log ‖σ (r j).value‖ ≤ center E p + budget E ∧
        |log ‖σ (r j).value‖ - center E p| ≤ (Module.finrank ℚ E:ℝ) * budget E) ∧
      ∏ j, ((r j).value : E) = (Algebra.norm ℤ a.value : E) := by
  obtain ⟨m,hm⟩ := initial v g pr
  obtain ⟨a,ha,hi⟩ := balanced (Fact.out : p.Prime).pos sp hm
  have hn := norm_single sp ha
  let w := order.trans (Equiv.ofBijective (position v g) (position_bijective sp v g))
  refine ⟨a,w,fun j => rotate a (order j),ha,hn,fun _ => rfl,fun _ => rfl,
    fun j => transport ha (order j),?_,?_⟩
  · intro j σ
    let ψ := σ.comp (order j).toRingHom
    exact ⟨hi ψ,center_error hn hi ψ⟩
  · exact (order.prod_comp (fun t => t (a.value : E))).trans (orbit_product a.value)

omit [IsGalois ℚ E] in
theorem center_le : center E p ≤ Real.log p := by
  have hp := (Fact.out : p.Prime).one_le
  exact div_le_self (Real.log_nonneg (by exact_mod_cast hp))
    (by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ E))

end
end Erdos366.RunFactors
