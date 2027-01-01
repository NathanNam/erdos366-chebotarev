import SK1173End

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


open Real Finset
set_option maxHeartbeats 2000000

/-- Log radii for U, U E₀ and U V from Spectral 4743–47.
Here c is the logarithm of the absolute value of the denominator. -/
def rRate1176 (c V : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then -(V+c)-log 5 else if i = 1 then -c-log 5 else -log 5

/-- Mode R with a single combined coefficient for the initial noises. -/
theorem threeTerms1176 {V : ℝ} {x c₀ y w : ℂ}
    (hc : c₀ ≠ 0) (hx : ‖x‖ ≤ exp V) (hy : ‖y‖ ≤ 3) (hw : ‖w‖ ≤ 1) :
    ∑ i : Fin 3, exp (rRate1176 (log ‖c₀‖) V i) *
      ‖(![c₀*x,c₀*y,w] : Fin 3 → ℂ) i‖ ≤ 1 := by
  have hc' := norm_pos_iff.mpr hc
  have h5 : (0 : ℝ) < 5 := by norm_num
  have a : exp (-(V + log ‖c₀‖) - log 5) * ‖c₀*x‖ ≤ 1/5 := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hc'.le)
      (exp_pos _).le).trans_eq ?_
    rw [exp_sub,exp_neg,exp_add,exp_log hc',exp_log h5]
    field_simp
  have b : exp (-log ‖c₀‖ - log 5) * ‖c₀*y‖ ≤ 3/5 := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hc'.le)
      (exp_pos _).le).trans_eq ?_
    rw [exp_sub,exp_neg,exp_log hc',exp_log h5]
    field_simp
  have c : exp (-log 5) * ‖w‖ ≤ 1/5 := by
    refine (mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans_eq ?_
    rw [exp_neg,exp_log h5,mul_one,one_div]
  rw [Fin.sum_univ_three]
  change exp (-(V + log ‖c₀‖) - log 5) * ‖c₀*x‖ +
    exp (-log ‖c₀‖ - log 5) * ‖c₀*y‖ + exp (-log 5) * ‖w‖ ≤ 1
  linarith only [a,b,c]

/-- Spectral 4845–47. The initial noises are indexed by the pieces,
whereas the terminal noise is a single symbol for the entire sector. -/
theorem five1176 {A : Type} [Fintype A] {V : ℝ} {x c₀ w : ℂ} {y : A → ℂ}
    (hc : c₀ ≠ 0) (hx : ‖x‖ ≤ exp V) (hn : Fintype.card A ≤ 3)
    (hy : ∀ j, ‖y j‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ∑ i : Fin 3, exp (rRate1176 (log ‖c₀‖) V i) *
      ‖(![c₀*x,c₀*(∑ j, y j),w] : Fin 3 → ℂ) i‖ ≤ 1 := by
  refine threeTerms1176 hc hx ?_ hw
  calc
    ‖∑ j, y j‖ ≤ ∑ j, ‖y j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : A, (1:ℝ) := sum_le_sum fun j _ => hy j
    _ = (Fintype.card A : ℝ) := by simp
    _ ≤ 3 := by exact_mod_cast hn


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rRate1176
#print axioms Erdos366.Skeleton.Neutral.threeTerms1176
#print axioms Erdos366.Skeleton.Neutral.five1176
