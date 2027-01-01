import H57Remainder
import V57Phase
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Erdos366.Phase Filter
open Matrix Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n S : Type} [Fintype ι] [Fintype n] [DecidableEq n]
variable (ρ : ι → ℝ)
variable (l : List (SignalNode ι S n)) (e k : n → ι) (p : n → ℝ)

variable {R : Type} [CommRing R] (τ : R →+* ℂ) (P : MvPolynomial ι R)

def ideal (s : S) (x : ι → ℂ) (z : ι → ℂ) :=
  energy (tail p) k (family ρ l) (rotateRow ρ e) z s x

def major (η : ℝ) (b : ℕ) (s : S) (x : ι → ℂ) (t : (ι → ℂ) × ℂ) : ℝ :=
  b * (ideal ρ l e k p s x t.1 / 2 + Real.log ‖value τ P t.1 t.2‖ + 2 * (η/3))

def region (M : ℝ) : Set ((ι → ℂ) × ℂ) :=
  {t | t.1 ∈ torus ρ ∧ ‖t.2‖ ≤ Real.exp (-M)}

omit [Fintype ι] in
theorem value_continuous :
    Continuous (fun t : (ι → ℂ) × ℂ => value τ P t.1 t.2) := by
  simp only [value, phi_eval]
  simp only [← MvPolynomial.eval_map]
  exact continuous_const.add ((continuous_const.sub continuous_snd).mul
    ((MvPolynomial.map τ P).continuous_eval.comp continuous_fst))

theorem ideal_continuous (s : S) (x : ι → ℂ) :
    ContinuousOn (ideal ρ l e k p s x) (torus ρ) := by
  have h := (score_analytic (tail p) k (nodes (family ρ l s)) (rotateRow ρ e)
    (disk ρ) (fun z hz => family_disk ρ l z hz s) (fun _ hz => row_disk ρ e hz) x).continuousOn
  refine (Complex.continuous_re.comp_continuousOn (h.mono (torus_subset ρ))).congr ?_
  intro z hz
  have ht := family_torus ρ l e hz
  exact (score_boundary (tail p) k _ _ z (ht.1 s) ht.2 x).symm

theorem major_continuous (η : ℝ) (b : ℕ) (s : S) (x : ι → ℂ) (M : ℝ)
    (hv : ∀ t ∈ region ρ M, value τ P t.1 t.2 ≠ 0) :
    ContinuousOn (major ρ l e k p τ P η b s x) (region ρ M) := by
  have hc := (ideal_continuous ρ l e k p s x).comp (continuous_fst.continuousOn)
    (show Set.MapsTo Prod.fst (region ρ M) (torus ρ) from fun _ h => h.1)
  have hl := (value_continuous τ P).continuousOn.norm.log
    (fun t ht => norm_ne_zero_iff.mpr (hv t ht))
  exact continuousOn_const.mul (((hc.div_const 2).add hl).add continuousOn_const)

end
end Erdos366.Hermite
