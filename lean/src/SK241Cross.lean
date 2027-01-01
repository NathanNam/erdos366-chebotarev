import SK147Portal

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



/-- The shared coordinate determines the coupling phase, even if the
two amplitudes have unrelated arguments. -/
theorem crossPhase241 {R y : ℝ} (hR : 0 < R) (u v a : ℂ) :
    let c := u * v / (R:ℂ)
    (star c * (u * a / y) * (v * star a / y)).re =
      R * ‖c‖^2 * (‖a‖^2/y^2) := by
  intro c
  have hc : u * v = (R:ℂ)*c := (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')).symm
  have eq : star c * (u * a / y) * (v * star a / y) =
      ((R * ‖c‖^2 * (‖a‖^2/y^2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_pow,Complex.ofReal_pow,← Complex.conj_mul',← Complex.mul_conj',
      ← Complex.star_def]
    calc
      _ = (u * v) * star c * (a * star a) / (y:ℂ)^2 := by
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by rw [hc]; simp only [div_eq_mul_inv]; ring
  rw [eq,Complex.ofReal_re]

theorem crossSize241 {m n z : ℝ} (hm : 0 < m) (hn : 0 < n) (hz : 0 < z) (u v : ℂ) :
    let R := z+m+n
    ‖u‖^2 = m * (R/(z+m)) → ‖v‖^2 = n * (R/(z+n)) →
    ‖u * v / (R:ℂ)‖^2 = m*n/((z+m)*(z+n)) := by
  intro R hu hv
  have hR : 0 < R := add_pos (add_pos hz hm) hn
  have hm' := add_pos hz hm
  have hn' := add_pos hz hn
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,div_pow,mul_pow,hu,hv]
  field_simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.crossPhase241
#print axioms Erdos366.Skeleton.Neutral.crossSize241
