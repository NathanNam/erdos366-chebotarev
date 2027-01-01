import CZ12Groups

namespace Erdos366.RunFactors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

open Erdos366.RegisterGate Erdos366.MarkerGate Erdos366.LeafScale
open Erdos366.UniformStep Erdos366.SourceCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Cone.Proof
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Beal.ProbeCalculus
variable {β : Type} {G : ℕ} {V : ℝ}

variable {k : ℕ} {J : Type} [Fintype J]
  {ps : Fin k → ℕ} {R : Fin k → List (Entry β E)}

/-- Give each run one copy of the Galois group. The remaining index
is the completion. No change to the given chronological order is made. -/
theorem multipliers [IsGalois ℚ E] (e : Option (J × Gal(E/ℚ)) ≃ Fin k)
    (last : Closing G V (ps (e none)) (R (e none)))
    (groups : ∀ b : J, Singles G V (fun a => ps (e (some (b,a))))
      (fun a => R (e (some (b,a))))) :
    ∃ m : Fin k → β → Multiplier E, (∀ j, Slot G V (ps j) (R j) (m j)) ∧
      ∀ i, ∃ z : ℤ, z ≠ 0 ∧ ∏ j, ((m j i).value : E) = (z:E) := by
  obtain ⟨endm,hend,prime⟩ := closing_factor last
  choose runs good using fun b => singles_factors (groups b)
  let data : Option (J × Gal(E/ℚ)) → β → Multiplier E
    | none => endm
    | some (b,a) => runs b a
  let m := fun j => data (e.symm j)
  have at_index (x : Option (J × Gal(E/ℚ))) : m (e x) = data x :=
    congrArg data (e.symm_apply_apply x)
  refine ⟨m,?_,?_⟩
  · intro j
    obtain ⟨x,rfl⟩ := e.surjective j
    rw [at_index]
    cases x with
    | none => exact hend
    | some pair => exact (good pair.1).1 pair.2
  · intro i
    choose z he using fun b => (good b).2 i
    let Z : ℤ := (ps (e none) : ℤ) * ∏ b, z b
    have eq : ∏ j, ((m j i).value : E) = (Z:E) := by
      rw [← e.prod_comp (fun j => ((m j i).value : E)),Fintype.prod_option,Fintype.prod_prod_type]
      simp only [at_index,data,prime,he,Z,Int.cast_mul,Int.cast_prod,Int.cast_natCast]
    refine ⟨Z,?_,eq⟩
    intro h
    have nz : ∏ j, ((m j i).value : E) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => RingOfIntegers.coe_ne_zero_iff.mpr (m j i).ne
    exact nz (eq.trans (by rw [h,Int.cast_zero]))

end
end Erdos366.RunFactors
