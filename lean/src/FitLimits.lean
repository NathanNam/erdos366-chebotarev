import FitPeak

/-! Quotient log continuity for every nondegenerate test, including arbitrary
orders of previous rows. No choice of maximizing column is assumed. -/
namespace Erdos366.GraphFit
open Erdos366.DMap
open Global366 Global366.SlotEnergy Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange
open Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith NumberField
open Profile366 Weighted93 Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 15000

open Erdos366.DMapCheck Filter
open scoped Topology ComplexConjugate

variable {F : Type} [Field F] [NumberField F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

variable (d : Presentation x y P S L n) {A : Residual F n S} {g : ℕ → Padding d}


theorem peak_log_limit (h : UniformMetric d g) (τ : F →ₐ[ℚ] ℂ)
    (M : (Coord n S → ℂ) → Prop) (r : Coord n S → ℂ) (hz : M 0)
    (hm : ∀ c : ℂ, ∀ w, M w → M (c • w))
    (hp : 0 < peak qHex M r) :
    Tendsto (fun t : ℕ => Real.log (peak (graphSq d (g t) τ) M r) + Real.log t)
      atTop (𝓝 (Real.log (peak qHex M r))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let a := Real.exp (-(ε/2))
  have ha : 0 < a := Real.exp_pos _
  have hsmall : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd : 0 < 1 - a^2 := by nlinarith
  filter_upwards [h _ hd, eventually_gt_atTop 0] with t ht ht'
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht'
  obtain ⟨hl,hu⟩ := peak_compare d τ ht' M r hz hm hp ha (ht τ)
  have hlp := mul_pos (div_pos ha ht0) hp
  have hgp := hlp.trans_le hl
  have low := Real.log_le_log hlp hl
  have high := Real.log_le_log (mul_pos (mul_pos ha ht0) hgp) hu
  have ha' : Real.log a = -(ε/2) := Real.log_exp _
  rw [Real.log_mul (div_pos ha ht0).ne' hp.ne', Real.log_div ha.ne' ht0.ne', ha'] at low
  rw [Real.log_mul (mul_pos ha ht0).ne' hgp.ne', Real.log_mul ha.ne' ht0.ne', ha'] at high
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

def restrictTo (b : Option S) (prev : (Coord n S → ℂ) → Prop) (w : Coord n S → ℂ) : Prop :=
  (∀ j, d.form.priority (block j) < d.form.priority b → w j = 0) ∧ prev w

def targetPeak (b : Option S) (r : Coord n S → ℂ) (prev : (Coord n S → ℂ) → Prop) :=
  peak qHex (restrictTo d b prev) r

theorem gs_limit (h : UniformMetric d g) (b : Option S) (r : Coord n S → ℂ)
    (prev : (Coord n S → ℂ) → Prop) (hz : prev 0)
    (hm : ∀ c : ℂ, ∀ w, prev w → prev (c • w)) (hp : 0 < targetPeak d b r prev) :
    Tendsto (fun t : ℕ => graphGS d (g t) b r prev + Real.log t) atTop
      (𝓝 (Real.log (targetPeak d b r prev))) := by
  have lim (τ : F →ₐ[ℚ] ℂ) := peak_log_limit d h τ (restrictTo d b prev) r
    ⟨fun _ _ => rfl,hz⟩
    (fun c w hw => ⟨fun j hj => by simp [hw.1 j hj],hm c w hw.2⟩) hp
  have he : (Module.finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have q := (tendsto_finsetSum univ (fun τ _ => lim τ)).div_const (Module.finrank ℚ F : ℝ)
  simp only [sum_add_distrib, sum_const, card_univ, AlgHom.card, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ _ he] at q
  simpa only [targetPeak,graphGS,peak,readings,restrictTo,and_assoc] using q

end
end Erdos366.GraphFit

#print axioms Erdos366.GraphFit.peak_log_limit
#print axioms Erdos366.GraphFit.gs_limit
