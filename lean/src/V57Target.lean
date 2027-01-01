import V57Score
import V57Exp
import V57Approx
namespace Erdos366.Phase
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n S : Type} [Fintype ι] [Fintype n] [DecidableEq n]
variable (ρ : ι → ℝ)
variable (l : List (SignalNode ι S n)) (e k : n → ι) (p : n → ℝ)
variable [Fintype S] [DecidableEq ι]
variable {R : Type} [CommRing R] (σ : R →+* ℂ) (hd : DenseRange σ)

omit [Fintype ι] [DecidableEq ι] in
theorem zero_in_disk : (0 : ι → ℂ) ∈ disk ρ := by
  intro i _
  rw [Metric.mem_closedBall,Pi.zero_apply,dist_self]
  exact (Real.exp_pos _).le

theorem H_zero : H ρ l e k p 0 = 0 :=
  correction_zero (tail p) k (family ρ l) (rotateRow ρ e)

theorem H_continuous : ContinuousOn (H ρ l e k p) (disk ρ) :=
  (correction_analytic (tail p) k (family ρ l) (rotateRow ρ e) (disk ρ)
    (family_disk ρ l) (fun _ hx => row_disk ρ e hx)).continuousOn

include hd in
/-- Polynomial approximation directly in the coefficient ring, with
the constant term removed in that same ring. -/
theorem H_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial ι R, MvPolynomial.constantCoeff P = 0 ∧
      ∀ z ∈ disk ρ, ‖MvPolynomial.eval₂ σ z P -
        (Complex.exp (-(H ρ l e k p z) / 2) - 1)‖ < ε := by
  let : CompactSpace (↥(disk ρ)) := isCompact_iff_compactSpace.mp (disk_compact ρ)
  have ha := correction_ap ρ l e k p (ap_coordinate (disk ρ) σ hd)
  refine approx_zero (disk ρ) σ hd (zero_in_disk ρ)
    (f := fun z => Complex.exp (-(H ρ l e k p z) / 2) - 1) (ap_target ha) ?_ hε
  simp only [H_zero,neg_zero,zero_div,Complex.exp_zero,sub_self]

end
end Erdos366.Phase
