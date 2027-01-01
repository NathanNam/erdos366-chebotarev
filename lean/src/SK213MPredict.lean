import SK213MCenters

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset
open scoped BigOperators
variable {I : Type} [Fintype I] {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
  {F : Type}

/-- The mean correction is constant on every advice fibre. It is added
to the estimate before division by the prefix. -/
def predictor213 (v : I → ℂ) (Y : ∀ i, X i → ℂ) (hat : F → ℂ) (p : ℕ) (f : F) : ℂ :=
  (hat f + ∑ i, v i * (𝔼 x, Y i x)) / (p:ℂ)

/-- After centering, division by the prefix subtracts exactly log p from
the logarithmic bound. There is no term for the size of the index set. -/
theorem predicted213 (H : (∀ i, X i) → ℂ) (r : (∀ i, X i) → F)
    (v : I → ℂ) (Y : ∀ i, X i → ℂ) (hat : F → ℂ) {p : ℕ} (hp : p ≠ 0)
    (hH : ∀ x, H x = hat (r x) + ∑ i, v i * Y i (x i))
    (S : I → ℝ) {D h : ℝ} (hv : (∑ i, ‖v i‖^2 * (S i)^2) ≤ Real.exp D ^ 2)
    (hY : ∀ i, (𝔼 y, ‖Y i y‖^2) ≤ (S i * Real.exp h)^2) :
    (𝔼 x, ‖H x / (p:ℂ) - predictor213 v Y hat p (r x)‖^2) ≤
      Real.exp (D+h-Real.log p)^2 := by
  have eq (x : ∀ i, X i) : ‖H x / (p:ℂ) - predictor213 v Y hat p (r x)‖^2 =
      ‖∑ i, v i * (Y i (x i) - (𝔼 y, Y i y))‖^2 / (p:ℝ)^2 := by
    rw [hH,predictor213,← sub_div,add_sub_add_left_eq_sub,← sum_sub_distrib,
      norm_div,Complex.norm_natCast,div_pow]
    simp_rw [mul_sub]
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  rw [Real.exp_sub, Real.exp_log hp', div_pow]
  simp_rw [eq, div_eq_mul_inv]
  rw [← expect_mul]
  exact mul_le_mul_of_nonneg_right (weighted213 v Y S hv hY) (by positivity)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.predictor213
#print axioms Erdos366.Skeleton.Neutral.predicted213
