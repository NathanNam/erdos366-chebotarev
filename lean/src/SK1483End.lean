import SK1482End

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


open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

variable {a b y Z h : ℝ} {M N : ℕ}

theorem chord1483 (x t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    exp (t*x) ≤ 1-t+t*exp x := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ x)
    (sub_nonneg.mpr hu) ht (sub_add_cancel _ _)
  simpa only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] using h

theorem simple1483 {m n : ℝ} (hm : 0 < m) (hy : 0 < y) (hz : 0 < Z)
    (hu : m ≤ 1+a*n/y) (hb : m*b = n) (he : Z^2 = y^2+a*b*y)
    (hl : 0 ≤ weight1481 a b y Z) (hr : weight1481 a b y Z ≤ 1) :
    m*Z^2 * exp (weight1481 a b y Z * theta1481 a) ≤
      y^2 + 2*a*exp (theta1481 a)*n*y := by
  refine (mul_le_mul_of_nonneg_left (chord1483 _ _ hl hr) (by positivity : 0 ≤ m*Z^2)).trans ?_
  have h₁ : m*Z^2 * weight1481 a b y Z = 2*a*n*y := by
    unfold weight1481
    rw [← hb]
    field_simp
  have h₂ : m * Z^2 = m*y^2+a*n*y := by rw [he,← hb]; ring
  have h₃ : m*y^2 ≤ y^2+a*n*y := by
    apply (mul_le_mul_of_nonneg_right hu (sq_nonneg y)).trans_eq
    field_simp
  rw [mul_add,mul_sub,mul_one,← mul_assoc,h₁,h₂]
  linarith only [h₃]

theorem uniform1483 (N : ℕ) (Y : ℝ) (hy : 0 < y) (he : 1+Y^2 = y^2) (ha : 0 < a) :
    optimum1477 N Y ≤ log (y^2 + 2*a*exp (theta1481 a)*((N-1:ℕ):ℝ)*y) := by
  let m := pick1481 N a y
  let n : ℝ := ((N-1:ℕ):ℝ)
  let b : ℝ := n/m
  let z := sqrt (y^2+a*b*y)
  let h : ℝ := (((N-1)/m:ℕ):ℝ)
  obtain ⟨hm,hu,hle,hb⟩ := ceiling1481 N ha hy
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have h₀ : 0 ≤ b := hh.trans hle
  obtain ⟨hz,hz',hz₂,hl,hr⟩ := scale1481 ha hy h₀ hb
  have hd := exponent1482 hy ha h₀ hb hz₂ hz' hz hh hle
  have hc := simple1483 (a:=a) (n:=n) hm' hy hz hu (mul_div_cancel₀ n hm'.ne') hz' hl hr
  have hp : 0 < (m:ℝ) * z^2 := mul_pos hm' (pow_pos hz 2)
  refine (bounds1477 N Y hm hz).2.trans (le_trans ?_ (log_le_log (mul_pos hp (exp_pos _)) hc))
  rw [log_mul hp.ne' (exp_pos _).ne',log_exp]
  change log ((m:ℝ)*z^2) + (1+Y^2+h*(sqrt (2*z^2+h^2)+h))/z^2 - 1 ≤ _
  rw [he,add_sub_assoc]
  exact add_le_add le_rfl hd


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.chord1483
#print axioms Erdos366.Skeleton.Neutral.simple1483
#print axioms Erdos366.Skeleton.Neutral.uniform1483
