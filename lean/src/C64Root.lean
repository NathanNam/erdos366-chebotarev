import OAI.NumberTheory.Beal.Jets.Tap
import OAI.NumberTheory.Beal.Segre.Labels
import Mathlib.FieldTheory.Finite.GaloisField

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val

variable {F : Type} [Field F] [Finite F] 

/- The residue map need only supply p^k-th roots for the chosen finite labels.
The full rings in the inner system need not be perfect. -/
omit [Z.WindowLaws] in
theorem label_lift [CharP F p] (k : ℕ) (label : ∀ j, F → Z.R j)
    (hl : ∀ᶠ j in Z.U, ∃ φ : F →+* Segre.Modp v.resPrime (Z.R j),
      ∀ x, Segre.modp v.resPrime (label j x) = φ x) :
    ∃ lift : ∀ j, F → T Z (k+1) j, ∀ᶠ j in Z.U, ∀ x,
    (p:T Z (k+1) j)^k * lift j x = W.map (Red.mk p) (W.final (label j x)) := by
  let : ExpChar F p := ExpChar.prime v.resPrime.property
  have hr (x : F) : ∃ y : F, y^(p^k) = x :=
    Finite.surjective_of_injective
      (iterateFrobenius F p k).injective x
  choose r hr using hr
  refine ⟨fun j x => W.teich (Red.mk p (label j (r x))), ?_⟩
  filter_upwards [hl] with j hj
  obtain ⟨φ,hφ⟩ := hj
  intro x
  have he : Red.mk p (label j (r x)) ^ (p^k) = Red.mk p (label j x) := by
    change Segre.modp v.resPrime _ ^ (p^k) = Segre.modp v.resPrime _
    rw [hφ,hφ,← map_pow,hr]
  rw [W.p_pow_final Red.cast_self, W.map_final,mul_comm]
  ext i
  rw [W.slot_teich_mul,W.slot_final,W.slot_final]
  split
  · rename_i h
    rw [h,he,mul_one]
  · exact mul_zero _

end
end Erdos366.Columns
