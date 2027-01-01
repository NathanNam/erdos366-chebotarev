import CZ12Root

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

/-- The constant depends on the field alone. -/
def budget (E : Type) [Field E] [NumberField E] := log (2 * (cone_bound E).choose)

theorem budget_nonneg (E : Type) [Field E] [NumberField E] : 0 ≤ budget E :=
  Real.log_nonneg (by linarith only [(cone_bound E).choose_spec.1])

/-- Balance one generator before taking its conjugates. Use an integral
upper rounding of the geometric mean to apply the norm-one cone bound. -/
theorem balanced (hp : 0 < p) (sp : Split E p)
    {v : PPlace E p} {g : Gal(E/ℚ)} {m : Multiplier E} (gen : Generates v {g} m) :
    ∃ a : Multiplier E, Generates v {g} a ∧
      ∀ σ : E →+* ℂ, log ‖σ a.value‖ ≤ center E p + budget E := by
  obtain ⟨k,hk,hp',hk'⟩ := root_round E hp
  have sm := small_norm m.value hk (by rw [norm_single sp gen];exact hp')
  have knz : (k : E) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have nz := RingOfIntegers.coe_ne_zero_iff.mpr m.ne
  obtain ⟨u,hu⟩ := (cone_bound E).choose_spec.2 _ (div_ne_zero nz knz) sm
  let a : Multiplier E := ⟨(u : 𝓞 E) * m.value,mul_ne_zero u.ne_zero m.ne⟩
  refine ⟨a,(Ideal.span_singleton_mul_left_unit u.isUnit _).trans gen,?_⟩
  intro σ
  have eq : (algebraMap (𝓞 E) E) a.value = ((u : 𝓞 E) : E) * ((m.value : E) / k) * k := by
    change (algebraMap (𝓞 E) E) ((u : 𝓞 E) * m.value) = _
    rw [map_mul,mul_assoc,div_mul_cancel₀ _ knz]
  have hz := RingOfIntegers.coe_ne_zero_iff.mpr a.ne
  have pos := norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hz)
  apply (Real.log_le_iff_le_exp pos).mpr
  have hB := (cone_bound E).choose_spec.1
  rw [eq,map_mul,norm_mul,map_natCast,Complex.norm_natCast,exp_add,budget,exp_log (by linarith only [hB])]
  exact (mul_le_mul (hu σ) hk' (Nat.cast_nonneg _) (zero_le_one.trans hB)).trans (le_of_eq (by ring))

end
end Erdos366.RunFactors
