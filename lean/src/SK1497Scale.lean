import SK1495End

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


open Real Asymptotics

omit [IsGalois ℚ E] in
theorem reservePart1497 (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (h : splitSequence E pr p₀) :
    Tendsto (fun G : ℕ => reserveDepth d p₀ G / (G:ℝ)^99) atTop (𝓝 0) := by
  have hlog : Tendsto (fun G : ℕ => (Real.log G)^3 / (G:ℝ)^99) atTop (𝓝 0) := by
    have t := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
      (show (0:ℝ) < ((99:ℕ):ℝ) by norm_num)).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Real.rpow_natCast] using t.tendsto_div_nhds_zero
  let c := ((Finset.univ.lcm fun l => (2:ℕ)^d.depth l : ℕ) : ℝ)
  have hc := (h.1.mul hlog).const_mul c
  rw [mul_zero, mul_zero] at hc
  apply hc.congr'
  filter_upwards [eventually_gt_atTop 1] with G hG
  have hg : 1 < (G:ℝ) := by exact_mod_cast hG
  change c * (Real.log (p₀ G) / (Real.log G)^3 * ((Real.log G)^3 / (G:ℝ)^99)) = _
  rw [div_mul_div_cancel₀ (pow_pos (log_pos hg) 3).ne', ← mul_div_assoc]
  rfl

omit [IsGalois ℚ E] in
theorem widthScale1497 (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) (h : splitSequence E pr p₀)
    (W : ℕ → ℝ) (hw : Tendsto (fun G : ℕ => W G / (G:ℝ)^100) atTop (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop, ∀ r : ℝ,
      |r - W G| ≤ (G:ℝ) * |reserveDepth d p₀ G| → |r / (G:ℝ)^100 - 1| ≤ ε := by
  intro ε hε
  have hp : 0 < ε / 2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hw _ hp,
    Metric.tendsto_nhds.mp (reservePart1497 d p₀ pr h) _ hp,
    eventually_gt_atTop 0] with G hw' hd hG
  rw [Real.dist_eq] at hw'
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (by positivity : 0 ≤ (G:ℝ)^99)] at hd
  intro r hr
  have hG' : 0 < (G:ℝ) := by exact_mod_cast hG
  have ha : |r / (G:ℝ)^100 - W G / (G:ℝ)^100| ≤ ε/2 := by
    rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (G:ℝ)^100)]
    apply (div_le_div_of_nonneg_right hr (by positivity : 0 ≤ (G:ℝ)^100)).trans
    rw [show (G:ℝ)^100 = (G:ℝ) * (G:ℝ)^99 from pow_succ' _ 99,
      mul_div_mul_left _ _ hG'.ne']
    exact hd.le
  exact (abs_sub_le _ _ _).trans ((add_le_add ha hw'.le).trans_eq (add_halves ε))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reservePart1497
#print axioms Erdos366.Skeleton.Neutral.widthScale1497
