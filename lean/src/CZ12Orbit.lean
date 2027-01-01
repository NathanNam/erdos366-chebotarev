import CW11Choose

namespace Erdos366.RunFactors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

/-- The finite fibre has degree-many elements at a split prime. -/
theorem fibre_card (hp : p.Prime) (sp : Split E p) :
    Nat.card (PPlace E p) = Module.finrank ℚ E := by
  let s := Places E {p}
  have allp : AboveAll s p := by
    intro v h
    exact (mem_places _ _).mpr (Finset.mem_singleton.mpr h)
  let W : PPlace E p ≃ ↥(fibre s p) :=
    { toFun := fun v => ⟨v.val, Finset.mem_filter.mpr ⟨allp _ v.property, v.property⟩⟩
      invFun := fun v => ⟨v.val, (Finset.mem_filter.mp v.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr W, Nat.card_eq_fintype_card, split_count s p hp allp sp,
    RingOfIntegers.rank]

/-- The place for τ(a) is a pullback by g τ⁻¹ g⁻¹. -/
def position (v : PPlace E p) (g τ : Gal(E/ℚ)) : PPlace E p :=
  v.comap (g * τ⁻¹ * g⁻¹).toRingHom

theorem position_bijective [IsGalois ℚ E] [Fact p.Prime]
    (sp : Split E p) (v : PPlace E p) (g : Gal(E/ℚ)) :
    Function.Bijective (position v g) := by
  have inj : Function.Injective (position v g) := by
    intro t u eq
    have he := distinct sp v (a₁ := g * t⁻¹ * g⁻¹) (a₂ := g * u⁻¹ * g⁻¹)
      (congrArg (fun w : PPlace E p => w.val.asIdeal) eq)
    exact inv_injective (mul_left_cancel (mul_right_cancel he))
  have hc : Nat.card (PPlace E p) = Nat.card Gal(E/ℚ) := by
    rw [fibre_card (Fact.out : p.Prime) sp, IsGalois.card_aut_eq_finrank]
  let : Finite (PPlace E p) := Nat.finite_of_card_ne_zero
    (hc.symm ▸ Nat.card_pos.ne' : Nat.card (PPlace E p) ≠ 0)
  exact (Nat.bijective_iff_injective_and_card (position v g)).mpr ⟨inj,hc.symm⟩

end
end Erdos366.RunFactors
