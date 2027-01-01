import SK155Metric
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

/-- Transfer peaks both ways under relative control. The dilation u is real. -/
theorem realCompare (Q : (Coord n S → ℂ) → ℝ) (hzero : Q 0 = 0)
    (hQ : ∀ (c : ℂ) w, Q (c • w) = ‖c‖^2 * Q w)
    (M : (Coord n S → ℂ) → Prop) (r : Coord n S → ℂ) (hz : M 0)
    (hm : ∀ c : ℂ, ∀ w, M w → M (c • w))
    (hp : 0 < peak qHex M r) {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (h : ∀ w, |(u^2)⁻¹ * Q w - qHex w| ≤ (1-a^2)*qHex w) :
    (a/u) * peak qHex M r ≤ peak Q M r ∧ (a*u) * peak Q M r ≤ peak qHex M r := by
  have hg : (readings Q M r).Nonempty := ⟨_,0,by simp [hzero],hz,rfl⟩
  have hh : (readings qHex M r).Nonempty :=
    ⟨_,0,by simp [qHex,dualSquare,unhex_apply],hz,rfl⟩
  have bdd : BddAbove (readings qHex M r) := by
    by_contra hn
    exact hp.ne' (Real.sSup_of_not_bddAbove hn)
  have f (w : Coord n S → ℂ) (hw : Q w ≤ 1) :
      qHex (((a*u:ℝ):ℂ) • w) ≤ 1 := by
    rw [qHex_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,mul_comm (a^2),mul_assoc]
    apply le_trans _ hw
    rw [← le_inv_mul_iff₀ (by positivity : 0 < u^2)]
    linarith only [(abs_le.mp (h w)).1]
  obtain ⟨bg,hg'⟩ := transfer_peak _ M r qHex (a*u) (by positivity) hm f hg bdd
  refine ⟨(transfer_peak _ M r _ (a/u) (by positivity) hm ?_ hh bg).2,hg'⟩
  intro w hw
  rw [hQ, Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,div_eq_mul_inv,mul_assoc]
  calc
    _ ≤ a^2 * (qHex w + (1-a^2)*qHex w) := by
      exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (h w)).2]) (sq_nonneg _)
    _ ≤ 1 := by nlinarith only [mul_nonneg (sq_nonneg (1-a^2)) (qHex_nonneg w), hw]

theorem realPeakLimit (Q : ℕ → (Coord n S → ℂ) → ℝ) (hzero : ∀ k, Q k 0 = 0)
    (hQ : ∀ k (c : ℂ) w, Q k (c • w) = ‖c‖^2 * Q k w)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ w : Coord n S → ℂ,
      |Real.exp (-2 * (k:ℝ)) * Q k w - qHex w| ≤ ε * qHex w)
    (M : (Coord n S → ℂ) → Prop) (r : Coord n S → ℂ) (hz : M 0)
    (hm : ∀ c : ℂ, ∀ w, M w → M (c • w))
    (hp : 0 < peak qHex M r) :
    Tendsto (fun k : ℕ => Real.log (peak (Q k) M r) + k)
      atTop (𝓝 (Real.log (peak qHex M r))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let a := Real.exp (-(ε/2))
  have ha : 0 < a := Real.exp_pos _
  have hsmall : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd : 0 < 1 - a^2 := by nlinarith
  filter_upwards [h _ hd] with k hk
  rw [show Real.exp (-2 * (k:ℝ)) = (Real.exp (k:ℝ)^2)⁻¹ by
    rw [sq,← Real.exp_add,← Real.exp_neg];congr 1;ring] at hk
  have hu := Real.exp_pos (k:ℝ)
  obtain ⟨hl,hr⟩ := realCompare (Q k) (hzero k) (hQ k) M r hz hm hp ha hu hk
  have hlp := mul_pos (div_pos ha hu) hp
  have hgp := hlp.trans_le hl
  have low := Real.log_le_log hlp hl
  have high := Real.log_le_log (mul_pos (mul_pos ha hu) hgp) hr
  have ha' : Real.log a = -(ε/2) := Real.log_exp _
  rw [Real.log_mul (div_pos ha hu).ne' hp.ne',Real.log_div ha.ne' hu.ne',ha',Real.log_exp] at low
  rw [Real.log_mul (mul_pos ha hu).ne' hgp.ne',Real.log_mul ha.ne' hu.ne',ha',Real.log_exp] at high
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.realPeakLimit
