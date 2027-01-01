import B57Source
namespace Erdos366.Score
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

open Filter Topology
open Erdos366.Hermite

abbrev Point (n : Type) := Matrix n n ℂ × (n → ℂ)
abbrev Err (n : Type) := (n → n → ℂ) × (n → ℂ)

variable (c : ℝ)

def perturb (p : Point n) (d : Err n) : Point n :=
  (p.1 + secondScale c (Matrix.of d.1), p.2 + firstScale c d.2)

def residual (p : Point n) (y : n → ℂ) (Z : Matrix n n ℂ) : Err n :=
  (fun i j => Z i j - ((Real.exp (2*c) : ℂ) • p.1) i j,
   fun i => y i - ((Real.exp c : ℂ) • p.2) i)

omit [Fintype n] [DecidableEq n] in
theorem perturb_zero (p : Point n) : perturb c p 0 = p := by
  have hz : Matrix.of ((0 : Err n).1) = (0 : Matrix n n ℂ) := rfl
  rw [perturb,hz,firstScale,secondScale,smul_zero,add_zero,
      show (0 : Err n).2 = 0 from rfl,smul_zero,add_zero]

omit [Fintype n] [DecidableEq n] in
theorem perturb_cont :
    Continuous (fun t : Point n × Err n => perturb c t.1 t.2) := by
  have hm : Continuous (fun t : Point n × Err n => Matrix.of t.2.1) :=
    continuous_matrix fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd.fst)
  exact (continuous_fst.fst.add ((continuous_const (y := (Real.exp (-2*c) : ℂ))).smul hm)).prodMk
    (continuous_fst.snd.add ((continuous_const (y := (Real.exp (-c) : ℂ))).smul continuous_snd.snd))

omit [Fintype n] [DecidableEq n] in
theorem perturb_residual (p : Point n) (y : n → ℂ) (Z : Matrix n n ℂ) :
    perturb c p (residual c p y Z) = (secondScale c Z, firstScale c y) := by
  have h (x : ℝ) : (Real.exp (-x) : ℂ) * (Real.exp x : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]
  have hm : Matrix.of (residual c p y Z).1 = Z - (Real.exp (2*c) : ℂ) • p.1 := rfl
  have hv : (residual c p y Z).2 = y - (Real.exp c : ℂ) • p.2 := rfl
  rw [perturb,hm,hv,firstScale,secondScale,firstScale,secondScale,neg_mul,
    smul_sub, smul_sub, smul_smul, smul_smul,h,h,one_smul,one_smul,
    add_sub_cancel,add_sub_cancel]

omit [DecidableEq n] in
theorem residual_small {ε : ℝ} (he : 0 < ε) {p : Point n} {y : n → ℂ} {Z : Matrix n n ℂ}
    (hy : ∀ i, ‖y i - ((Real.exp c : ℂ) • p.2) i‖ < ε)
    (hz : ∀ i j, ‖Z i j - ((Real.exp (2*c) : ℂ) • p.1) i j‖ < ε) :
    ‖residual c p y Z‖ < ε := by
  rw [Prod.norm_def,max_lt_iff,pi_norm_lt_iff he,pi_norm_lt_iff he]
  exact ⟨fun i => (pi_norm_lt_iff he).mpr (hz i),hy⟩
end
end Erdos366.Score
