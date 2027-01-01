import SK213Floor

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


open WindowPrice Finset
open scoped BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 7200000

variable {X : Type} [Fintype X] [Nonempty X] (f : X → 𝓞 E) {p : ℕ}

omit [NumberField E] [Nonempty X] in
/-- The modular prefix removes log p from each logarithmic radius
until the remaining resolution reaches zero. -/
theorem residue262 (hp : 0 < p) (φ : E →+* ℂ) {W : ℝ}
    (h : (𝔼 x, ‖φ (f x)‖^2) ≤ Real.exp W ^ 2) :
    (𝔼 x, ‖residue213 f p (fun u => modO p (f u)) (fun _ _ => 0) φ x‖^2) ≤
      Real.exp (max 0 (W - Real.log p)) ^2 := by
  have h₁ : 0 < (p : ℝ) := by exact_mod_cast hp
  simp only [residue213,sub_zero,norm_div,Complex.norm_natCast,div_pow,← expect_div]
  have hu := Real.exp_le_exp.mpr (le_max_right (0:ℝ) (W-Real.log p))
  rw [Real.exp_sub,Real.exp_log h₁] at hu
  refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans ?_
  rw [← div_pow]
  exact pow_le_pow_left₀ (by positivity) hu 2

omit [Fintype X] [Nonempty X] [NumberField E] in
theorem divisible262 {a b : X} (h : modO p (f a) = modO p (f b)) :
    (p : 𝓞 E) ∣ f a - f b :=
  modO_eq_zero.mp (by rw [map_sub,h,sub_self])

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residue262
#print axioms Erdos366.Skeleton.Neutral.divisible262
